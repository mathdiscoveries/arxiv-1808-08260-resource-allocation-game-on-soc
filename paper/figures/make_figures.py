"""Draw the hero graphic and the proof-architecture figure.

Both figures are schematic. Coordinates are in inches on one full-figure
axes, so every label is placed at its printed size (8 pt or larger).
"""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch, FancyBboxPatch

plt.rcParams.update({
    'font.family': 'sans-serif',
    'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
    'mathtext.fontset': 'stixsans',
})

NAVY = '#1B365D'
TEAL = '#0F766E'
AMBER = '#B45309'
CRIMSON = '#B91C1C'
SLATE = '#475569'
INK = '#0F172A'
LIGHT_NAVY = '#EEF2F7'
LIGHT_TEAL = '#ECFDF5'
LIGHT_AMBER = '#FEF3C7'
LIGHT_RED = '#FEF2F2'
GRAY_BG = '#F8FAFC'

OUTDIR = Path(__file__).resolve().parent
DPI = 300
FS = 8.0

ENDOWMENTS = ('$B$', '1', '1', '1', '$B$')
# (weight of the left player, weight of the right player) on each edge.
WEIGHTS = (('1', '3/5'), ('2/5', '1/2'), ('1/2', '8/15'), ('7/15', '1'))
PROFILE_A = ('4/5', '1/5', '1/2', '1/2')
PROFILE_B = ('4/5', '1/5', '3/5', '2/5')


def init_canvas(width, height):
    fig = plt.figure(figsize=(width, height), dpi=DPI)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, width)
    ax.set_ylim(0, height)
    ax.set_aspect('equal')
    ax.axis('off')
    return fig, ax


def panel(ax, x, y, w, h, *, fc=GRAY_BG, ec='#CBD5E1', lw=0.8):
    ax.add_patch(
        FancyBboxPatch((x, y),
                       w,
                       h,
                       boxstyle='round,pad=0,rounding_size=0.05',
                       facecolor=fc,
                       edgecolor=ec,
                       linewidth=lw,
                       zorder=0))


def label(ax, x, y, text, *, color=INK, fs=FS, bold=False, ha='center'):
    ax.text(x,
            y,
            text,
            ha=ha,
            va='center',
            fontsize=fs,
            color=color,
            fontweight='bold' if bold else 'normal',
            zorder=5)


def arrow(ax, start, end, *, color=SLATE, lw=1.0, rad=0.0):
    conn = f'arc3,rad={rad}' if rad else None
    ax.add_patch(
        FancyArrowPatch(start,
                        end,
                        arrowstyle='-|>',
                        mutation_scale=8,
                        color=color,
                        linewidth=lw,
                        connectionstyle=conn,
                        shrinkA=0,
                        shrinkB=0,
                        zorder=4))


def draw_path(ax, xs, y, *, r, names=None, fc=LIGHT_NAVY, ec=NAVY):
    for xa, xb in zip(xs, xs[1:]):
        ax.plot([xa, xb], [y, y], color=SLATE, lw=1.2, zorder=1)
    for k, x in enumerate(xs):
        ax.add_patch(Circle((x, y), r, fc=fc, ec=ec, lw=1.0, zorder=2))
        if names:
            label(ax, x, y - 0.004, names[k], color=NAVY, bold=True)


def draw_game_panel(ax):
    panel(ax, 0.05, 0.05, 2.15, 1.50)
    label(ax, 1.125, 1.42, 'Path game $G_B$', color=NAVY, fs=8.6, bold=True)
    xs = [0.29 + 0.42 * k for k in range(5)]
    y = 0.84
    draw_path(ax, xs, y, r=0.095, names='12345')
    for x, text in zip(xs, ENDOWMENTS):
        label(ax, x, 1.20, text, color=SLATE)
    for (xa, xb), (left, right) in zip(zip(xs, xs[1:]), WEIGHTS):
        mid = (xa + xb) / 2
        label(ax, mid, y + 0.15, left, color=TEAL)
        label(ax, mid, y - 0.15, right, color=AMBER)
    label(ax, 1.125, 0.47, 'top row: endowments', color=SLATE)
    label(ax, 1.125, 0.32, 'above edge: weight of left player', color=TEAL)
    label(ax, 1.125, 0.17, 'below edge: weight of right player',
          color=AMBER)


def draw_profile_row(ax, xs, y, amounts, *, color, fill, caption):
    draw_path(ax, xs, y, r=0.045, fc=fill, ec=color)
    for k, ((xa, xb), text) in enumerate(zip(zip(xs, xs[1:]), amounts)):
        differs = k >= 2
        label(ax, (xa + xb) / 2,
              y + 0.13,
              text,
              color=color if differs else SLATE,
              bold=differs)
    label(ax, (xs[0] + xs[-1]) / 2, y - 0.16, caption, color=color)


def draw_equilibria_panel(ax):
    panel(ax, 2.27, 0.05, 2.15, 1.50)
    label(ax, 3.345, 1.42, 'Two Nash equilibria', color=NAVY, fs=8.6,
          bold=True)
    xs = [2.45 + 0.4475 * k for k in range(5)]
    draw_profile_row(ax,
                     xs,
                     1.08,
                     PROFILE_A,
                     color=AMBER,
                     fill=LIGHT_AMBER,
                     caption='$A$: welfare 1831/400')
    draw_profile_row(ax,
                     xs,
                     0.60,
                     PROFILE_B,
                     color=TEAL,
                     fill=LIGHT_TEAL,
                     caption='$B^*$: welfare 9/2')
    label(ax, 3.345, 0.17, 'equilibrium set: path-connected', color=NAVY)


def draw_law_panel(ax):
    panel(ax, 4.49, 0.05, 1.97, 1.50)
    label(ax, 5.475, 1.42, 'Limit welfare: two atoms', color=NAVY, fs=8.6,
          bold=True)
    base = 0.50
    ax.plot([4.62, 6.33], [base, base], color=SLATE, lw=1.0, zorder=1)
    stems = ((4.98, 1.02, TEAL, '$B^*$', '9/2'),
             (5.97, 0.92, AMBER, '$A$', '1831/400'))
    for x, top, color, name, value in stems:
        ax.plot([x, x], [base, top], color=color, lw=2.4, zorder=3)
        ax.add_patch(Circle((x, top), 0.04, fc=color, ec=color, zorder=4))
        label(ax, x, top + 0.14, name, color=color, bold=True)
        label(ax, x, base - 0.13, value, color=color)
    label(ax, 5.475, 0.90, 'mass > 0', color=SLATE)
    label(ax, 5.475, 0.76, 'at both', color=SLATE)
    label(ax, 5.475, 0.62, '(schematic)', color=SLATE, fs=7.5)
    label(ax, 5.475, 0.17, 'hence not unimodal', color=CRIMSON, bold=True)


def make_hero():
    fig, ax = init_canvas(6.51, 1.60)
    draw_game_panel(ax)
    draw_equilibria_panel(ax)
    draw_law_panel(ax)
    fig.savefig(OUTDIR / 'hero_graphic.png', dpi=DPI, facecolor='white')
    plt.close(fig)


def box(ax, x, y, w, h, lines, *, fc, ec, head=None):
    panel(ax, x, y, w, h, fc=fc, ec=ec, lw=1.0)
    rows = ([head] if head else []) + list(lines)
    step = 0.135
    top = y + h / 2 + step * (len(rows) - 1) / 2
    for k, text in enumerate(rows):
        is_head = bool(head) and k == 0
        label(ax,
              x + w / 2,
              top - step * k,
              text,
              color=ec if is_head else INK,
              bold=is_head)


def make_architecture():
    fig, ax = init_canvas(6.51, 2.26)
    w, gap = 1.18, 0.13
    xs = [0.05 + (w + gap) * k for k in range(5)]
    hi, lo, h = 1.48, 0.68, 0.72
    mid_y = 1.08

    box(ax, xs[0], mid_y, w, h,
        ['path, 5 players', 'utility $u$, weights', 'leaf budget $B \\geq 1$'],
        fc=LIGHT_NAVY, ec=NAVY, head='Game $G_B$')
    box(ax, xs[1], mid_y, w, h,
        ['unique capped', 'closed-form max.', '(Proposition 1)'],
        fc=LIGHT_NAVY, ec=NAVY, head='Best response')
    box(ax, xs[2], hi, w, h,
        ['matched profiles', '3-segment paths', '(Proposition 2)'],
        fc=LIGHT_TEAL, ec=TEAL, head='Connected set')
    box(ax, xs[2], lo, w, h,
        ['$A$ and $B^*$ with', 'welfare gap 31/400', '(Proposition 3)'],
        fc=LIGHT_TEAL, ec=TEAL, head='Two equilibria')
    box(ax, xs[3], hi, w, h,
        ['open sets $I_A$, $I_B$', 'stop at $A$, at $B^*$', '(Theorems 4, 5, 8)'],
        fc=LIGHT_AMBER, ec=AMBER, head='Protocol P1')
    box(ax, xs[3], lo, w, h,
        ['invariant sets', 'entered w.p. > 0', '(Theorem 6)'],
        fc=LIGHT_AMBER, ec=AMBER, head='Protocol P2')
    box(ax, xs[4], mid_y, w, h,
        ['two atoms of the', 'limit welfare law', '(Theorem 7)'],
        fc=LIGHT_RED, ec=CRIMSON, head='Not unimodal')

    mid = mid_y + h / 2
    arrow(ax, (xs[0] + w, mid), (xs[1], mid))
    arrow(ax, (xs[0] + w * 0.72, mid_y + h), (xs[2], hi + 0.44), rad=-0.20)
    arrow(ax, (xs[1] + w, mid - 0.13), (xs[2], lo + 0.50))
    arrow(ax, (xs[2] + w, lo + 0.50), (xs[3], hi + 0.22))
    arrow(ax, (xs[2] + w, lo + 0.36), (xs[3], lo + 0.36))
    arrow(ax, (xs[3] + w, hi + 0.22), (xs[4], mid + 0.13))
    arrow(ax, (xs[3] + w, lo + 0.50), (xs[4], mid - 0.13))

    panel(ax, 0.04, 0.05, 6.43, 0.54, fc=GRAY_BG, ec='#CBD5E1')
    label(ax, 3.255, 0.45,
          'Lean 4 kernel: 5 main theorems + 3 supporting propositions (8 of 8 compared)',
          color=NAVY, bold=True)
    label(ax, 3.255, 0.30,
          'compute.py: exact rational re-checks of the best responses, '
          'equilibria, move trees and measures',
          color=SLATE)
    label(ax, 3.255, 0.15,
          'simulation: observed frequencies only, never used as a proof step',
          color=SLATE)

    fig.savefig(OUTDIR / 'discovery_architecture.png', dpi=DPI,
                facecolor='white')
    plt.close(fig)


def main():
    make_hero()
    make_architecture()


if __name__ == '__main__':
    main()
