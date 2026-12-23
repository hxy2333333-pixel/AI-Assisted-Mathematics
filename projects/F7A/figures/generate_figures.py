#!/usr/bin/env python3
"""
Generate publication-grade vector figures (PDF and SVG) for the paper:
"Time-Optimal Coordination of Two Translating Unit Discs in the Empty Plane"

All curves, trajectories, and curvature profiles are computed directly from
Theorem 1, Equation (1) (optimal lift), and Equation (2) (signed curvatures).
"""

import os
import math
import numpy as np
from scipy import optimize
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle

# Publication typography and styling
plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Times New Roman", "serif"],
    "mathtext.fontset": "cm",
    "axes.linewidth": 0.9,
    "axes.edgecolor": "#2d3748",
    "axes.labelcolor": "#1a202c",
    "xtick.color": "#2d3748",
    "ytick.color": "#2d3748",
    "text.color": "#1a202c",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "figure.dpi": 200,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.08,
})

NAVY = "#1b365d"
CRIMSON = "#a61c3c"
TEAL = "#1f7a8c"
AMBER = "#b7791f"
SLATE = "#4a5568"
FORBIDDEN_FILL = "#e2e8f0"


def rot(angle):
    c, s = math.cos(angle), math.sin(angle)
    return np.array([[c, -s], [s, c]])


def J(v):
    return np.array([-v[1], v[0]])


def oriented_turn(r0, r1, eta):
    a0 = math.atan2(r0[1], r0[0])
    a1 = math.atan2(r1[1], r1[0])
    d = eta * (a1 - a0)
    d = d % (2 * math.pi)
    if d <= 0:
        d += 2 * math.pi
    return d


def build_ref_path_data(r0, r1, eta):
    norm0 = np.linalg.norm(r0)
    norm1 = np.linalg.norm(r1)
    alpha0 = math.acos(min(1.0, 1.0 / norm0))
    alpha1 = math.acos(min(1.0, 1.0 / norm1))
    l0 = math.sqrt(max(0.0, norm0**2 - 1.0))
    l1 = math.sqrt(max(0.0, norm1**2 - 1.0))
    D = oriented_turn(r0, r1, eta)
    arc_len = D - alpha0 - alpha1
    u0 = r0 / norm0

    def n_of(w):
        return rot(eta * w) @ u0

    def e_of(w):
        return eta * J(n_of(w))

    return {
        "r0": r0, "r1": r1, "eta": eta,
        "alpha0": alpha0, "alpha1": alpha1,
        "l0": l0, "l1": l1, "D": D, "arc_len": arc_len,
        "n_of": n_of, "e_of": e_of,
        "n0": n_of(alpha0), "e0": e_of(alpha0),
        "n1": n_of(D - alpha1), "e1": e_of(D - alpha1),
    }


def solve_class_dual(r0, r1, M, eta):
    """Maximize H_gamma(p) over ||p|| <= 1 with exact boundary check."""
    data = build_ref_path_data(r0, r1, eta)
    l0, l1 = data["l0"], data["l1"]
    n0, n1 = data["n0"], data["n1"]
    a0, a1 = data["alpha0"], data["D"] - data["alpha1"]
    n_of = data["n_of"]

    nodes, weights = np.polynomial.legendre.leggauss(96)
    ws = 0.5 * (a1 - a0) * nodes + 0.5 * (a1 + a0)
    wts = 0.5 * (a1 - a0) * weights
    ns = np.array([n_of(w) for w in ws])

    def H_and_grad(p):
        b0 = np.dot(p, n0)
        b1 = np.dot(p, n1)
        bs = ns @ p
        f0 = math.sqrt(max(1e-15, 1.0 - b0 * b0))
        f1 = math.sqrt(max(1e-15, 1.0 - b1 * b1))
        fs = np.sqrt(np.maximum(1e-15, 1.0 - bs * bs))
        val = np.dot(p, M) + l0 * f0 + l1 * f1 + np.sum(wts * fs)
        U = l0 * (b0 / f0) * n0 + l1 * (b1 / f1) * n1 + np.sum((wts * bs / fs)[:, None] * ns, axis=0)
        grad = M - U
        return val, grad, U

    # Check Corollary 4 boundary candidate first
    V = r1 - r0
    D_plus = M + V
    D_minus = M - V
    d = max(np.linalg.norm(D_plus), np.linalg.norm(D_minus))
    for sigma, D_sig in ((+1.0, D_plus), (-1.0, D_minus)):
        if abs(np.linalg.norm(D_sig) - d) < 1e-12 and d > 0:
            p_cand = D_sig / d
            es = np.array([data["e_of"](w) for w in ws])
            pe_min = min(sigma * np.dot(p_cand, data["e0"]),
                         sigma * np.dot(p_cand, data["e1"]),
                         float(np.min(sigma * (es @ p_cand))))
            if pe_min > 1e-9:
                T0 = l0 / (sigma * np.dot(p_cand, data["e0"])) + l1 / (sigma * np.dot(p_cand, data["e1"])) + float(np.sum(wts / (sigma * (es @ p_cand))))
                if T0 <= d + 1e-12:
                    val, grad, U = H_and_grad(p_cand)
                    return p_cand, d, grad, U, data

    def neg_obj_q(q):
        nq2 = np.dot(q, q)
        denom = math.sqrt(1.0 + nq2)
        p = q / denom
        val, grad, _ = H_and_grad(p)
        dq = (grad - np.dot(grad, p) * p) / denom
        return -val, -dq

    res = optimize.minimize(neg_obj_q, np.zeros(2), jac=True, method="BFGS", options={"gtol": 1e-13, "maxiter": 500})
    q_opt = res.x
    p_opt = q_opt / math.sqrt(1.0 + np.dot(q_opt, q_opt))
    val, grad, U = H_and_grad(p_opt)
    return p_opt, val, grad, U, data


def integrate_lifted_trajectory(A0, B0, A1, B1, eta, n_pts=400):
    m0 = 0.5 * (A0 + B0)
    r0 = 0.5 * (A0 - B0)
    m1 = 0.5 * (A1 + B1)
    r1 = 0.5 * (A1 - B1)
    M = m1 - m0
    p, T_opt, W, U, data = solve_class_dual(r0, r1, M, eta)
    l0, l1 = data["l0"], data["l1"]
    a0, a1 = data["alpha0"], data["D"] - data["alpha1"]
    n_of = data["n_of"]

    r_list, m_list, t_list = [], [], []
    curr_m = m0.copy()
    curr_t = 0.0

    # 1. First tangent arm
    if l0 > 1e-12:
        b0 = np.dot(p, data["n0"])
        f0 = math.sqrt(1.0 - b0 * b0)
        ss = np.linspace(0.0, l0, max(20, int(n_pts * 0.25)))
        for s in ss:
            r_list.append(r0 + s * data["e0"])
            m_list.append(curr_m + s * (b0 / f0) * data["n0"])
            t_list.append(curr_t + s / f0)
        curr_m = m_list[-1].copy()
        curr_t = t_list[-1]
    else:
        r_list.append(r0.copy())
        m_list.append(curr_m.copy())
        t_list.append(curr_t)

    # 2. Circular arc
    ws = np.linspace(a0, a1, n_pts)
    gn, gw = np.polynomial.legendre.leggauss(4)
    for i in range(1, len(ws)):
        w_prev, w_curr = ws[i - 1], ws[i]
        wm = 0.5 * (w_curr - w_prev) * gn + 0.5 * (w_curr + w_prev)
        ww = 0.5 * (w_curr - w_prev) * gw
        dm = np.zeros(2)
        dt = 0.0
        for wj, wtj in zip(wm, ww):
            nj = n_of(wj)
            bj = np.dot(p, nj)
            fj = math.sqrt(1.0 - bj * bj)
            dm += wtj * (bj / fj) * nj
            dt += wtj / fj
        curr_m = curr_m + dm
        curr_t = curr_t + dt
        r_list.append(n_of(w_curr))
        m_list.append(curr_m.copy())
        t_list.append(curr_t)

    # 3. Second tangent arm
    if l1 > 1e-12:
        b1 = np.dot(p, data["n1"])
        f1 = math.sqrt(1.0 - b1 * b1)
        ss = np.linspace(0.0, l1, max(20, int(n_pts * 0.25)))[1:]
        r_start = data["n1"]
        m_start = curr_m.copy()
        t_start = curr_t
        for s in ss:
            r_list.append(r_start + s * data["e1"])
            m_list.append(m_start + s * (b1 / f1) * data["n1"])
            t_list.append(t_start + s / f1)
        curr_m = m_list[-1].copy()
        curr_t = t_list[-1]

    lift_end_idx = len(r_list) - 1

    # 4. Appended common translation if ||W|| > 1e-7
    lam = np.linalg.norm(W)
    if lam > 1e-7:
        zs = np.linspace(0.0, 1.0, 60)[1:]
        m_start = curr_m.copy()
        t_start = curr_t
        for z in zs:
            r_list.append(r1.copy())
            m_list.append(m_start + z * W)
            t_list.append(t_start + z * lam)
        curr_m = m_list[-1].copy()
        curr_t = t_list[-1]

    r_arr = np.array(r_list)
    m_arr = np.array(m_list)
    t_arr = np.array(t_list)
    return {
        "p": p, "T": T_opt, "W": W, "lam": lam, "lift_end_idx": lift_end_idx,
        "t": t_arr, "A": m_arr + r_arr, "B": m_arr - r_arr, "r": r_arr, "m": m_arr, "data": data
    }


def make_fig1(out_dir):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 4.15))

    # --- Panel (a): Relative-space obstacle and reference paths ---
    r0 = np.array([-2.15, -0.55])
    r1 = np.array([2.05, 0.75])

    disc = Circle((0, 0), 1.0, facecolor=FORBIDDEN_FILL, edgecolor=SLATE, linewidth=1.1, zorder=2)
    ax1.add_patch(disc)
    ax1.text(0, 0, r"$\|r\| < 1$" + "\n(forbidden)", ha="center", va="center", fontsize=8.3, color=SLATE, zorder=3)

    ax1.plot([r0[0], r1[0]], [r0[1], r1[1]], color="#a0aec0", linestyle=":", linewidth=1.2, zorder=3,
             label=r"Obstructed segment $[r_0,r_1]$")

    d_pos = build_ref_path_data(r0, r1, +1)
    ws_pos = np.linspace(d_pos["alpha0"], d_pos["D"] - d_pos["alpha1"], 200)
    arc_pos = np.array([d_pos["n_of"](w) for w in ws_pos])
    path_pos = np.vstack([r0, arc_pos, r1])
    ax1.plot(path_pos[:, 0], path_pos[:, 1], color=NAVY, linewidth=2.0, zorder=5,
             label=r"$\gamma_{+,0}$ ($\eta=+1$, CCW)")

    d_neg = build_ref_path_data(r0, r1, -1)
    ws_neg = np.linspace(d_neg["alpha0"], d_neg["D"] - d_neg["alpha1"], 200)
    arc_neg = np.array([d_neg["n_of"](w) for w in ws_neg])
    path_neg = np.vstack([r0, arc_neg, r1])
    ax1.plot(path_neg[:, 0], path_neg[:, 1], color=CRIMSON, linewidth=1.7, linestyle="--", zorder=4,
             label=r"$\gamma_{-,0}$ ($\eta=-1$, CW)")

    ax1.scatter([r0[0], r1[0]], [r0[1], r1[1]], color="#1a202c", s=34, zorder=7)
    ax1.scatter([d_pos["n0"][0], d_pos["n1"][0]], [d_pos["n0"][1], d_pos["n1"][1]], color=NAVY, s=24, zorder=7)

    ax1.plot([0, r0[0]], [0, r0[1]], color=SLATE, linewidth=0.7, linestyle="-.", zorder=3)
    ax1.plot([0, d_pos["n0"][0]], [0, d_pos["n0"][1]], color=NAVY, linewidth=0.8, linestyle="-.", zorder=3)
    ax1.plot([0, d_pos["n1"][0]], [0, d_pos["n1"][1]], color=NAVY, linewidth=0.8, linestyle="-.", zorder=3)

    w_mid = 0.5 * (d_pos["alpha0"] + d_pos["D"] - d_pos["alpha1"])
    n_mid = d_pos["n_of"](w_mid)
    e_mid = d_pos["e_of"](w_mid)
    ax1.annotate("", xy=n_mid + 0.65 * n_mid, xytext=n_mid,
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.3), zorder=8)
    ax1.annotate("", xy=n_mid + 0.65 * e_mid, xytext=n_mid,
                 arrowprops=dict(arrowstyle="->", color=AMBER, lw=1.3), zorder=8)
    ax1.text(*(n_mid + 0.78 * n_mid), r"$n$", color=TEAL, fontsize=9.5, ha="center", va="center", fontweight="bold")
    ax1.text(*(n_mid + 0.80 * e_mid), r"$e$", color=AMBER, fontsize=9.5, ha="center", va="center", fontweight="bold")

    ax1.text(r0[0] - 0.12, r0[1] - 0.24, r"$r_0$", fontsize=10, ha="right", fontweight="bold")
    ax1.text(r1[0] + 0.10, r1[1] + 0.14, r"$r_1$", fontsize=10, ha="left", fontweight="bold")
    mid_arm0 = 0.5 * (r0 + d_pos["n0"])
    ax1.text(mid_arm0[0] + 0.05, mid_arm0[1] - 0.25, r"$\ell_0$", color=NAVY, fontsize=9.2)
    mid_arm1 = 0.5 * (r1 + d_pos["n1"])
    ax1.text(mid_arm1[0] + 0.14, mid_arm1[1] - 0.18, r"$\ell_1$", color=NAVY, fontsize=9.2)
    ax1.text(-0.52, -0.58, r"$\alpha_0$", color=NAVY, fontsize=8.8)

    ax1.set_aspect("equal")
    ax1.set_xlim(-2.75, 2.65)
    ax1.set_ylim(-1.95, 1.95)
    ax1.set_xlabel(r"$r_x$")
    ax1.set_ylabel(r"$r_y$")
    ax1.set_title(r"(a) Relative-space obstacle and reference paths $\gamma_{\pm,0}$")
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#cbd5e0")
    ax1.grid(True, linestyle=":", linewidth=0.5, color="#cbd5e0", zorder=0)

    # --- Panel (b): Dual disc ||p|| <= 1 and elliptic norm ---
    dual_disc = Circle((0, 0), 1.0, facecolor="#f7fafc", edgecolor=SLATE, linewidth=1.1, zorder=2)
    ax2.add_patch(dual_disc)
    theta = np.linspace(0, 2 * math.pi, 400)

    p_vec = np.array([0.70, 0.22])
    ax2.annotate("", xy=p_vec, xytext=(0, 0),
                 arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=1.8), zorder=7)
    ax2.scatter([p_vec[0]], [p_vec[1]], color=CRIMSON, s=30, zorder=8)
    ax2.text(p_vec[0] - 0.12, p_vec[1] - 0.19, r"$p \in \overline{\mathbb{D}}$", color=CRIMSON, fontsize=9.3, fontweight="bold")

    ang_n = math.radians(118)
    nv = np.array([math.cos(ang_n), math.sin(ang_n)])
    ev = J(nv)
    ax2.annotate("", xy=nv, xytext=(0, 0), arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.3), zorder=6)
    ax2.annotate("", xy=ev, xytext=(0, 0), arrowprops=dict(arrowstyle="->", color=AMBER, lw=1.3), zorder=6)
    ax2.text(nv[0] - 0.13, nv[1] + 0.06, r"$n$", color=TEAL, fontsize=9.5, fontweight="bold")
    ax2.text(ev[0] - 0.15, ev[1] - 0.04, r"$e$", color=AMBER, fontsize=9.5, fontweight="bold")

    e_circ = np.column_stack([np.cos(theta), np.sin(theta)])
    n_circ = np.column_stack([np.sin(theta), -np.cos(theta)])
    fp_vals = np.sqrt(1.0 - (n_circ @ p_vec) ** 2)
    ax2.plot(fp_vals * e_circ[:, 0], fp_vals * e_circ[:, 1], color=NAVY, linewidth=1.8, zorder=5,
             label=r"$f_p(e) = \sqrt{1-(p\cdot n)^2}$")

    b_val = np.dot(p_vec, nv)
    f_val = math.sqrt(1.0 - b_val * b_val)
    vA = b_val * nv + f_val * ev
    vB = b_val * nv - f_val * ev
    ax2.plot([vA[0], vB[0]], [vA[1], vB[1]], color=SLATE, linestyle="--", linewidth=1.0, zorder=4)
    ax2.scatter([vA[0], vB[0]], [vA[1], vB[1]], color=[NAVY, TEAL], s=32, zorder=8)
    ax2.annotate("", xy=vA, xytext=(0, 0), arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.2, ls=":"), zorder=5)
    ax2.annotate("", xy=vB, xytext=(0, 0), arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.2, ls=":"), zorder=5)
    ax2.text(vA[0] - 0.05, vA[1] - 0.18, r"$\dot A = bn+fe$", color=NAVY, fontsize=8.4, ha="center")
    ax2.text(vB[0] - 0.05, vB[1] + 0.14, r"$\dot B = bn-fe$", color=TEAL, fontsize=8.4, ha="center")
    ax2.text(0.56, -0.82, r"$\|\dot A\|=\|\dot B\|=1$", color=SLATE, fontsize=8.4, ha="center")

    ax2.set_aspect("equal")
    ax2.set_xlim(-1.42, 1.42)
    ax2.set_ylim(-1.35, 1.35)
    ax2.set_xlabel(r"$p_x$")
    ax2.set_ylabel(r"$p_y$")
    ax2.set_title(r"(b) Dual disc $\overline{\mathbb{D}}$, elliptic norm $f_p$, and unit-speed lift")
    ax2.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#cbd5e0")
    ax2.grid(True, linestyle=":", linewidth=0.5, color="#cbd5e0", zorder=0)

    plt.tight_layout(w_pad=2.0)
    for ext in ("pdf", "svg", "png"):
        fig.savefig(os.path.join(out_dir, f"fig1_geometry_and_reference.{ext}"))
    plt.close(fig)


def make_fig2(out_dir):
    A0 = np.array([-2.0, 0.0])
    A1 = np.array([2.0, 0.0])
    B0 = np.array([0.0, 0.0])
    B1 = np.array([0.0, 0.0])
    traj = integrate_lifted_trajectory(A0, B0, A1, B1, eta=-1, n_pts=500)
    h = traj["p"][0]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 4.15))

    # --- Panel (a): Trajectories ---
    A_arr, B_arr = traj["A"], traj["B"]
    mid_idx = len(A_arr) // 2

    ax1.add_patch(Circle(A0, 1.0, facecolor=NAVY, alpha=0.06, edgecolor=NAVY, lw=0.8, ls=":", zorder=1))
    ax1.add_patch(Circle(B0, 1.0, facecolor=CRIMSON, alpha=0.06, edgecolor=CRIMSON, lw=0.8, ls=":", zorder=1))
    ax1.add_patch(Circle(A_arr[mid_idx], 1.0, facecolor=NAVY, alpha=0.10, edgecolor=NAVY, lw=1.0, ls="--", zorder=2))
    ax1.add_patch(Circle(B_arr[mid_idx], 1.0, facecolor=CRIMSON, alpha=0.10, edgecolor=CRIMSON, lw=1.0, ls="--", zorder=2))

    a_circ = 0.493
    R_circ = (4.0 + a_circ**2) / (2.0 * a_circ)
    yc = a_circ - R_circ
    phi_max = math.atan2(2.0, R_circ - a_circ)
    phis = np.linspace(-phi_max, phi_max, 200)
    x_circ = R_circ * np.sin(phis)
    y_circ = yc + R_circ * np.cos(phis)
    ax1.plot(x_circ, y_circ, color=AMBER, lw=1.3, ls="--", zorder=4,
             label=r"Circular arc ($a=0.493$, $L>4.1601$)")

    ax1.plot(A_arr[:, 0], A_arr[:, 1], color=NAVY, lw=2.1, zorder=6,
             label=r"Optimal $A(t)$ ($T_{\mathrm{opt}}\approx 4.15667$)")
    ax1.plot(B_arr[:, 0], B_arr[:, 1], color=CRIMSON, lw=2.0, zorder=6,
             label=r"Optimal $B(t)$ (closed loop)")

    ax1.scatter([A0[0], A1[0]], [A0[1], A1[1]], color=NAVY, s=30, zorder=8)
    ax1.scatter([B0[0]], [B0[1]], color=CRIMSON, s=30, zorder=8)
    ax1.scatter([A_arr[mid_idx, 0], B_arr[mid_idx, 0]], [A_arr[mid_idx, 1], B_arr[mid_idx, 1]],
                color=[NAVY, CRIMSON], s=28, marker="D", zorder=9)

    ax1.plot([A_arr[mid_idx, 0], B_arr[mid_idx, 0]], [A_arr[mid_idx, 1], B_arr[mid_idx, 1]],
             color=SLATE, lw=0.9, ls="-.", zorder=5)

    ax1.text(A0[0] - 0.05, A0[1] - 0.30, r"$A_0=(-2,0)$", color=NAVY, fontsize=8.3, ha="center")
    ax1.text(A1[0] + 0.05, A1[1] - 0.30, r"$A_1=(2,0)$", color=NAVY, fontsize=8.3, ha="center")
    ax1.text(0.18, 0.07, r"$B_0=B_1$", color=CRIMSON, fontsize=8.3, ha="left")
    ax1.text(0.0, A_arr[mid_idx, 1] + 0.22, r"$y_A(\frac{T}{2})\approx 0.45801$", color=NAVY, fontsize=8.3, ha="center")
    ax1.text(0.75, B_arr[mid_idx, 1] - 0.06, r"$y_B(\frac{T}{2})\approx -1.54199$", color=CRIMSON, fontsize=8.3, ha="left", va="center")

    ax1.set_aspect("equal")
    ax1.set_xlim(-3.25, 3.25)
    ax1.set_ylim(-2.95, 1.65)
    ax1.set_xlabel(r"$x$")
    ax1.set_ylabel(r"$y$")
    ax1.set_title(r"(a) Optimal trajectories for the pass-around instance")
    ax1.legend(loc="lower center", frameon=True, facecolor="white", framealpha=0.94, edgecolor="#cbd5e0", fontsize=7.7)
    ax1.grid(True, linestyle=":", linewidth=0.5, color="#cbd5e0", zorder=0)

    # --- Panel (b): Curvatures ---
    ws = np.linspace(0.0, math.pi, 400)
    f_vals = np.sqrt(1.0 - (h * np.cos(ws)) ** 2)
    pe_vals = h * np.sin(ws)
    eta = -1.0
    kA = eta * (f_vals - pe_vals)
    kB = eta * (f_vals + pe_vals)
    prod = kA * kB

    ax2.plot(ws / math.pi, kA, color=NAVY, lw=2.0, label=r"$\kappa_A(w) = -(f - h\sin w)$")
    ax2.plot(ws / math.pi, kB, color=CRIMSON, lw=2.0, label=r"$\kappa_B(w) = -(f + h\sin w)$")
    ax2.plot(ws / math.pi, prod, color=TEAL, lw=1.5, ls="--",
             label=r"$\kappa_A\kappa_B = 1 - h^2 \approx 0.29799$")
    ax2.axhline(0.0, color=SLATE, lw=0.7, ls=":")

    ax2.scatter([0.5, 0.5], [-(1 - h), -(1 + h)], color=[NAVY, CRIMSON], s=26, zorder=8)
    ax2.annotate(r"$-(1-h)\approx -0.1621$", xy=(0.5, -(1 - h)), xytext=(0.56, -0.06),
                 fontsize=8.0, color=NAVY, arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.8))
    ax2.annotate(r"$-(1+h)\approx -1.8379$", xy=(0.5, -(1 + h)), xytext=(0.56, -1.52),
                 fontsize=8.0, color=CRIMSON, arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.8))

    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(-2.05, 0.52)
    ax2.set_xticks([0.0, 0.25, 0.5, 0.75, 1.0])
    ax2.set_xticklabels([r"$0$", r"$\pi/4$", r"$\pi/2$", r"$3\pi/4$", r"$\pi$"])
    ax2.set_xlabel(r"Relative arc angle $w$")
    ax2.set_ylabel(r"Signed curvature (physical time)")
    ax2.set_title(r"(b) Nonconstant analytic curvatures along the arc")
    ax2.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#cbd5e0", fontsize=7.7)
    ax2.grid(True, linestyle=":", linewidth=0.5, color="#cbd5e0", zorder=0)

    plt.tight_layout(w_pad=2.0)
    for ext in ("pdf", "svg", "png"):
        fig.savefig(os.path.join(out_dir, f"fig2_pass_around_trajectories.{ext}"))
    plt.close(fig)


def make_fig3(out_dir):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 4.1))

    # --- Panel (a): Interior maximizer (||p|| < 1, T_opt > d, unique) ---
    A0_a = np.array([-2.6, -0.4])
    B0_a = np.array([0.4, 0.2])
    A1_a = np.array([1.2, 0.6])
    B1_a = np.array([-1.6, -0.8])
    t_pos = integrate_lifted_trajectory(A0_a, B0_a, A1_a, B1_a, eta=+1, n_pts=400)
    t_neg = integrate_lifted_trajectory(A0_a, B0_a, A1_a, B1_a, eta=-1, n_pts=400)
    best_a = t_pos if t_pos["T"] <= t_neg["T"] else t_neg
    d_a = max(np.linalg.norm(A1_a - A0_a), np.linalg.norm(B1_a - B0_a))

    ax1.plot(best_a["A"][:, 0], best_a["A"][:, 1], color=NAVY, lw=2.1, label=r"Optimal $A(t)$")
    ax1.plot(best_a["B"][:, 0], best_a["B"][:, 1], color=CRIMSON, lw=2.0, label=r"Optimal $B(t)$")
    ax1.plot([A0_a[0], A1_a[0]], [A0_a[1], A1_a[1]], color=NAVY, lw=0.8, ls=":", alpha=0.55)
    ax1.plot([B0_a[0], B1_a[0]], [B0_a[1], B1_a[1]], color=CRIMSON, lw=0.8, ls=":", alpha=0.55)

    mid_a = len(best_a["A"]) // 2
    ax1.add_patch(Circle(best_a["A"][mid_a], 1.0, facecolor=NAVY, alpha=0.09, edgecolor=NAVY, lw=0.9, ls="--"))
    ax1.add_patch(Circle(best_a["B"][mid_a], 1.0, facecolor=CRIMSON, alpha=0.09, edgecolor=CRIMSON, lw=0.9, ls="--"))

    ax1.scatter([A0_a[0], A1_a[0]], [A0_a[1], A1_a[1]], color=NAVY, s=30, zorder=8)
    ax1.scatter([B0_a[0], B1_a[0]], [B0_a[1], B1_a[1]], color=CRIMSON, s=30, zorder=8)
    ax1.text(A0_a[0] - 0.1, A0_a[1] - 0.35, r"$A_0$", color=NAVY, fontsize=9, fontweight="bold")
    ax1.text(A1_a[0] + 0.1, A1_a[1] + 0.2, r"$A_1$", color=NAVY, fontsize=9, fontweight="bold")
    ax1.text(B0_a[0] + 0.1, B0_a[1] + 0.22, r"$B_0$", color=CRIMSON, fontsize=9, fontweight="bold")
    ax1.text(B1_a[0] - 0.1, B1_a[1] - 0.38, r"$B_1$", color=CRIMSON, fontsize=9, fontweight="bold")

    ax1.text(0.03, 0.96,
             f"$\\|p\\|={np.linalg.norm(best_a['p']):.3f}<1$\n$T_{{\\mathrm{{opt}}}}={best_a['T']:.4f} > d={d_a:.4f}$",
             transform=ax1.transAxes, va="top", ha="left", fontsize=8.3,
             bbox=dict(boxstyle="round,pad=0.3", facecolor="white", edgecolor="#cbd5e0", alpha=0.92))

    ax1.set_aspect("equal")
    ax1.set_xlim(-3.2, 2.3)
    ax1.set_ylim(-2.4, 2.2)
    ax1.set_xlabel(r"$x$")
    ax1.set_ylabel(r"$y$")
    ax1.set_title(r"(a) Interior maximizer ($\|p\|<1$, unique motion)")
    ax1.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#cbd5e0")
    ax1.grid(True, linestyle=":", linewidth=0.5, color="#cbd5e0", zorder=0)

    # --- Panel (b): Boundary maximizer (boundary optimum A: r0=(1,0), r1=(0,1), M=(-2,2)) ---
    A0_b = np.array([1.0, 0.0])
    B0_b = np.array([-1.0, 0.0])
    A1_b = np.array([-2.0, 3.0])
    B1_b = np.array([-2.0, 1.0])
    t_b = integrate_lifted_trajectory(A0_b, B0_b, A1_b, B1_b, eta=+1, n_pts=400)
    d_b = max(np.linalg.norm(A1_b - A0_b), np.linalg.norm(B1_b - B0_b))
    idx_s = t_b["lift_end_idx"]

    # Plot lift and translation pieces clearly
    ax2.plot(t_b["A"][:, 0], t_b["A"][:, 1], color=NAVY, lw=2.2, label=r"Optimal $A(t)$ (straight line)")
    ax2.plot(t_b["B"][:idx_s + 1, 0], t_b["B"][:idx_s + 1, 1], color=CRIMSON, lw=2.0, label=r"Optimal $B(t)$ (detour arc)")
    ax2.plot(t_b["B"][idx_s:, 0], t_b["B"][idx_s:, 1], color=TEAL, lw=2.0, ls="--", label=r"Common translation $\lambda p$")

    ax2.scatter([t_b["A"][idx_s, 0], t_b["B"][idx_s, 0]],
                [t_b["A"][idx_s, 1], t_b["B"][idx_s, 1]],
                color=TEAL, s=36, marker="s", zorder=9)

    ax2.scatter([A0_b[0], A1_b[0]], [A0_b[1], A1_b[1]], color=NAVY, s=30, zorder=8)
    ax2.scatter([B0_b[0], B1_b[0]], [B0_b[1], B1_b[1]], color=CRIMSON, s=30, zorder=8)
    ax2.text(A0_b[0] + 0.14, A0_b[1] - 0.12, r"$A_0$", color=NAVY, fontsize=9, fontweight="bold")
    ax2.text(A1_b[0] - 0.38, A1_b[1] + 0.08, r"$A_1$", color=NAVY, fontsize=9, fontweight="bold")
    ax2.text(B0_b[0] - 0.38, B0_b[1] - 0.12, r"$B_0$", color=CRIMSON, fontsize=9, fontweight="bold")
    ax2.text(B1_b[0] - 0.38, B1_b[1] - 0.05, r"$B_1$", color=CRIMSON, fontsize=9, fontweight="bold")

    ax2.text(0.03, 0.04,
             f"$\\|p\\|=1$, $\\lambda={t_b['lam']:.3f}$\n$T_{{\\mathrm{{opt}}}}=d={d_b:.4f}$",
             transform=ax2.transAxes, va="bottom", ha="left", fontsize=8.3,
             bbox=dict(boxstyle="round,pad=0.3", facecolor="white", edgecolor="#cbd5e0", alpha=0.92))

    ax2.set_aspect("equal")
    ax2.set_xlim(-2.85, 1.85)
    ax2.set_ylim(-1.15, 3.65)
    ax2.set_xlabel(r"$x$")
    ax2.set_ylabel(r"$y$")
    ax2.set_title(r"(b) Boundary maximizer ($\|p\|=1$, Corollary 4)")
    ax2.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#cbd5e0", fontsize=7.6)
    ax2.grid(True, linestyle=":", linewidth=0.5, color="#cbd5e0", zorder=0)

    plt.tight_layout(w_pad=2.0)
    for ext in ("pdf", "svg", "png"):
        fig.savefig(os.path.join(out_dir, f"fig3_general_configurations.{ext}"))
    plt.close(fig)


if __name__ == "__main__":
    out = os.path.dirname(os.path.abspath(__file__))
    make_fig1(out)
    make_fig2(out)
    make_fig3(out)
    print("Regenerated fig1, fig2, fig3 cleanly.")
