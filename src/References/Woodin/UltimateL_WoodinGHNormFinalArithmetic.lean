import UltimateL_WoodinGHNormArithmeticBasis
import UltimateL_WoodinGHNormFinalLanes

/-! An arbitrary input that passes the full outer arithmetic test
must supply genuine internal arithmetic, not a chosen fake clock,
smaller real carrier, or incomplete finite-word space. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Validate the arithmetic chart and all its named fields through
the distinct g lane of the input packet (itself in outer lane f). -/
noncomputable def ghNormFinalArithmetic_t {k} (p q : Fin k) (u : Fin 7 → Fin k) : Rt_form_m k :=
  ghNormMainLaneAt (ghNormReadHelper (ghNormArithmeticNames_t p q u) id p q) id p q

theorem gh_norm_final_arithmetic_exact {k} {w R f g H A Q O C : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (lanes : GhNormThreeLanes (M:=M) w R f g H A Q O C)
    (p q : Fin k) (u : Fin 7 → Fin k) (v : Fin k → M.Domain)
    (vf : v p=f) (vg : v q=g) (vr : ∀i,M.mem (v i) R) :
    Rt_truth_d C R (ghNormFinalArithmetic_t p q u) v ↔
      ∃ b T G, GhNormChartBase (M:=M) w R f g T A G ∧ b.Valid Z R ∧ b.w=w ∧
        ∀ i, Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) G := by
  let body := ghNormArithmeticNames_t p q u
  have os : M.MemberSubset O R := fun z h => ((lanes.inner z).mp h).1
  have l := gh_norm_tagged_main_at Z real idx os lanes.rankSubset lanes.outer
    (ghNormReadHelper body id p q) id p q v vf vg vr
  have r := gh_norm_read_helper_exact Z real idx lanes.mainSubset lanes.arithSubset lanes.inner
    body id p q v vf vg vr
  exact l.trans (r.trans (gh_norm_arithmetic_names_exact Z real dc idx lanes.arithSubset p q u v vf vg vr))

/-- Successful real syntax installs exactly the native parser's
arithmetic structure, with no external helper names or selections. -/
theorem gh_norm_final_arithmetic_sound {k} {w R f g H A Q O C : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (lanes : GhNormThreeLanes (M:=M) w R f g H A Q O C)
    (p q : Fin k) (u : Fin 7 → Fin k) (v : Fin k → M.Domain)
    (vf : v p=f) (vg : v q=g) (vr : ∀i,M.mem (v i) R)
    (checked : Rt_truth_d C R (ghNormFinalArithmetic_t p q u) v) :
    ∃ b T G, GhNormArithmeticDiagram Z b w R f g T A G ∧
        ∀ i, Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) G := by
  obtain ⟨b,T,G,base,basis,bw,names⟩ :=
    (gh_norm_final_arithmetic_exact Z real dc idx lanes p q u v vf vg vr).mp checked
  exact ⟨b,T,G,⟨basis,bw,gh_norm_certificate_of_base Z real idx base,
    ⟨fun i=>v (u i),fun i=>⟨vr (u i),names i⟩⟩⟩,names⟩

#print axioms gh_norm_final_arithmetic_exact
#print axioms gh_norm_final_arithmetic_sound
end UltimateL.Intro.RankMarker
