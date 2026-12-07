import glob as _glob, os, pathlib
_plugins = os.environ.get("CS_PLUGINS") or (os.environ["CS_WORKDIR"].rpartition("/claude-science-work/")[0] if os.environ.get("CS_WORKDIR") else os.environ.get("HOME", "")) + "/.claude/plugins/synced/*"
try:
    _helper_files = [f for g in ("", "~g*") for f in _glob.glob(_plugins + "/claude-science" + g + "/skills/sci-core-figure-style/kernel.py") if os.path.isfile(f) and os.access(f, os.R_OK) and (_plugins == os.environ.get("CS_PLUGINS") or os.name == "posix" and all(not s.st_mode & (0o22 if s.st_gid else 2) and s.st_uid in (0, os.getuid()) for s in map(os.stat, [f, *list(pathlib.Path(f).parents)[:8]])))]
    exec(pathlib.Path(max(_helper_files, key=os.path.getctime) if len({f.rpartition("/claude-science")[0] for f in _helper_files}) == 1 else "/helpers-not-found").read_text(encoding="utf-8"))
except OSError:
    print("figure helpers not loaded")
    apply_figure_style = lambda **k: None
    set_frame = panel_letter = goodness_arrow = lambda *a, **k: None
    panel_crops = lambda *a, **k: {}
    render_check = lambda *a, **k: dict.fromkeys(("overlaps", "outside", "cut", "small", "on_data"), ())
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
apply_figure_style()
plt.rcParams.update({"font.size": 9, "axes.labelsize": 9, "axes.titlesize": 9, "xtick.labelsize": 7, "ytick.labelsize": 7,
                     "axes.spines.top": False, "axes.spines.right": False, "savefig.dpi": 400, "savefig.bbox": "tight"})

# Methods: cone45_boundary_term.png
# 1. For each integer height z from 0 to 20,000, count exactly the integer points (x, y) with x^2 + y^2 <= a*z^2, for a = 1 (45-degree cone), a = 2, and a = pi/3 (irrational slope).
# 2. Add up these counts to get N(T), the number of integer points in the cone up to height T.
# 3. Subtract the smooth volume terms a*pi*T^3/3 + a*pi*T^2/2, and divide what is left by T^(3/2).
# 4. Dashed lines: the predicted limits -kappa (a = 1), -kappa/sqrt(2) (a = 2) and 0 (irrational), with kappa = (8/(3*pi*sqrt(2))) * zeta(3/2)^2 * beta(3/2) / ((1 + 2^(-3/2)) * zeta(3)), from the Hardy-Voronoi series for the circle problem.
step = 25
idx = np.arange(200, T+1, step)
C45, C2, CIRR = "#1f4e9c", "#6a9fd4", "#8c8c8c"
fig, ax = plt.subplots(figsize=(7.2, 3.4))
ax.plot(idx, R1[idx]/idx**1.5, color=C45, lw=1.4)
ax.plot(idx, R2c[idx]/idx**1.5, color=C2, lw=1.1)
ax.plot(idx, Ri[idx]/idx**1.5, color=CIRR, lw=1.0)
for y, c in ((-kappa, C45), (-kappa/math.sqrt(2), C2), (0.0, CIRR)):
    ax.axhline(y, color=c, lw=0.8, ls="--")
xe = idx[-1]
ax.text(xe*1.01, R1[xe]/xe**1.5, "45° cone (x²+y² ≤ z²)", color=C45, va="center", fontsize=8)
ax.text(xe*1.01, R2c[xe]/xe**1.5, "x²+y² ≤ 2z²", color=C2, va="center", fontsize=8)
ax.text(xe*1.01, Ri[xe]/xe**1.5, "x²+y² ≤ (π/3)z²  (irrational slope)", color=CIRR, va="center", fontsize=8)
ax.text(1500, -kappa-0.13, f"predicted −κ = −{kappa:.4f}", color=C45, fontsize=7)
ax.set_xlabel("Cone height T")
ax.set_ylabel("[N(T) − volume terms] / T^(3/2)")
ax.set_title("Rational cones lose a fixed share of T^(3/2) lattice points; an irrational cone does not", loc="left")
ax.set_xlim(0, T*1.0); ax.margins(y=0.06)
fig.savefig("cone45_boundary_term.png")
found = render_check(fig, final_width_in=7.2, min_pt=7)
findings = {k: v for k, v in found.items() if v}
print("layout check:", findings if findings else ("not checked" if () in found.values() else "nothing found"))
scratch = pathlib.Path(os.environ.get("CS_WORKDIR", ".")).absolute() / ".cache"; scratch.mkdir(exist_ok=True)
from PIL import Image
im = Image.open("cone45_boundary_term.png"); w = 720
im.resize((w, round(im.height*w/im.width))).save(scratch/"whole.png")
plt.close(fig)
