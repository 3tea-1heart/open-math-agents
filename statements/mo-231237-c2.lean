-- corrects: mo-231237
import Mathlib

/-!
# Radon-Nikodym derivative as a limit of ratios over the intervals [x, x+h)

Source: https://mathoverflow.net/questions/231237
Credit: @yhay81

Question. Let F and G be measures on the real line with F ≪ G. Is it true that
dF/dG (x) = lim_{h → 0+} F [x, x+h) / G [x, x+h) for G-almost every x?
This is the only question in the body of the source. Not treated here: the comments of
the asker, which ask for references and whether G [x, x+h) / G [x-h, x+h] tends to 1/2.

What is corrected. The source takes the measures `sigma-finite (or at least
probability measures)`. The former edition allowed every sigma-finite measure and was
refuted with G the counting measure on the rationals, for which every interval has
infinite mass, so that already for F = G the ratio is ∞/∞. For F = G the ratios over
(x-h, x+h) in the theorem recalled by the source are then ∞/∞ as well. Here F and G are locally finite, that
is, finite on bounded intervals. This includes all probability measures, all finite
measures and the Lebesgue measure. There is no other restriction: G may have atoms, a
singular part, and gaps in its support.

Conventions. `F.rnDeriv G` is Mathlib's Radon-Nikodym derivative with values in [0, ∞].
The ratio is taken in [0, ∞]. The first part of the conclusion says that for G-almost
every x the denominator is positive for every h > 0, and it is finite for each h by local
finiteness, so the ratio is a genuine quotient. The limit is over h → 0 with h > 0.
-/

namespace OMA.S_mo_231237_c2

open MeasureTheory Filter Set Topology

theorem main : ∀ F G : Measure ℝ, IsLocallyFiniteMeasure F → IsLocallyFiniteMeasure G →
    F ≪ G →
    ∀ᵐ x ∂G, (∀ h : ℝ, 0 < h → 0 < G (Ico x (x + h))) ∧
      Tendsto (fun h : ℝ => F (Ico x (x + h)) / G (Ico x (x + h)))
        (𝓝[>] 0) (𝓝 (F.rnDeriv G x)) := by
  sorry

end OMA.S_mo_231237_c2
