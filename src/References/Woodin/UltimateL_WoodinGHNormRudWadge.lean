import UltimateL_WoodinGHDenseEval
import UltimateL_WoodinGHContinuous
import UltimateL_WoodinGHRealSeed

/-! The real part of *every* transitive rudimentary carrier containing
Baire space is a signed Wadge downset in the original ambient model.
The dense samples and the function's values there are each a single real.
Thus no map, basis, ranking, choice of codes, or internal model of KP is
assumed to belong to the carrier. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

private set_predicate RealDensePreimage / realDensePreimage_m (w R f g d c B x) in M :=
  ⟪∃ y ∈ B, GhDenseEval(w,R,f,g,d,c,x,y)⟫
private theorem preimage_delta {n} (w R f g d c B x : Term n) :
    (realDensePreimage_m w R f g d c B x).IsDelta0 := .existsMem _ (ghDenseEval_delta ..)

theorem gh_norm_rud_continuous_preimage {U w R f g A B : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (tr : M.TransitiveSet U) (rud : Rd_closed_d U)
    (ru : M.mem R U) (bu : M.mem B U) (ar : M.MemberSubset A R) (br : M.MemberSubset B R)
    (red : Reduces (M:=M) w R A B) : M.mem A U := by
  obtain ⟨F,mf,law⟩ := red
  obtain ⟨d,dr,codes⟩ := gh_dense_codes Z real idx
  obtain ⟨c,cr,code⟩ := codes F mf
  obtain ⟨C,cu,wu,core⟩ := gh_rud_closed_real_core Z real rud ru
  have rc := core.2.1
  have rsub := core.1 R rc
  have wenc := rd_transitive_enclosed_l K rud wu (real.1.transitive K)
  obtain ⟨E,eu,et,_,be⟩ := rd_bounded_enclosed_l K rud cu core.1 bu (fun x bx=>rsub x (br x bx))
  obtain ⟨W,wu',tw,cw,fields⟩ := rd_finite_enclosed_l K rud cu core.1 [w,B] (by
    intro t ht
    rcases List.mem_cons.mp ht with h|h
    · exact h ▸ wenc
    · have h' : t=B := by simpa using h
      exact h' ▸ ⟨E,eu,et,be⟩)
  have rw' := cw R rc
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ realDensePreimage_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ preimage_delta .. }
  let ρ : Env M 7 := ⟨fun i=>[w,R,f,g,d,c,B].get i,fun _=>w⟩
  have re := tw R rw'
  obtain ⟨P,pu,read⟩ := rd_separation_l K rud tr wu' tw φ ρ
    (Fin.cases (fields w (by simp)) (Fin.cases rw' (Fin.cases (re f fr) (Fin.cases (re g gr)
      (Fin.cases (re d dr) (Fin.cases (re c cr) (Fin.cases (fields B (by simp)) (fun i=>i.elim0)))))))) rw'
  suffices eq : A=P by exact eq ▸ pu
  apply Z.1.eq_of_same_members
  intro x
  have rule : M.mem x P ↔ M.mem x R ∧ RealDensePreimage (M:=M) w R f g d c B x := by
    rw [read];simp only [φ,schema_read,realDensePreimage_sat_l Z.1];rfl
  rw [rule]
  constructor
  · intro xa
    have xr := ar x xa
    obtain ⟨y,yr,xy⟩ := mf.1.2.1 x xr
    exact ⟨xr,y,(law x xr y yr xy).mp xa,(code x y xr yr).mpr xy⟩
  · rintro ⟨xr,y,yb,ev⟩
    exact (law x xr y (br y yb) ((code x y xr (br y yb)).mp ev)).mpr yb

theorem gh_norm_rud_signed_downward {U w R f g I A B : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (finite : Fseq_space_d J w w I) (tr : M.TransitiveSet U) (rud : Rd_closed_d U)
    (ru : M.mem R U) (bu : M.mem B U) (ar : M.MemberSubset A R) (br : M.MemberSubset B R)
    (le : GhSignedReducible Z R I A B) : M.mem A U := by
  rcases (gh_signed_iff_either_reduces Z real finite ar).mp le with red|⟨F,mf,neg⟩
  · exact gh_norm_rud_continuous_preimage Z real idx tr rud ru bu ar br red
  obtain ⟨C,cu,diff⟩ := rud.exists_l K .diff ru bu ru
  have cm y : M.mem y C ↔ M.mem y R ∧ ¬ M.mem y B := diff y
  exact gh_norm_rud_continuous_preimage Z real idx tr rud ru cu ar (fun y cy=>((cm y).mp cy).1)
    ⟨F,mf,fun x xr y yr xy => (neg x xr y yr xy).trans ((cm y).trans (and_iff_right yr)).symm⟩

#print axioms gh_norm_rud_continuous_preimage
#print axioms gh_norm_rud_signed_downward
end UltimateL.Intro.RankMarker
