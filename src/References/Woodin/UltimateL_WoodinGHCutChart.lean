import UltimateL_WoodinGHCutRow
import UltimateL_WoodinGHVoteSolution

/-! Form the chart without selecting presentations or representatives along the ordinal. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {w R θ P I F E D G U L A B p q d κ x y z f g a b s t n i j N : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    {h k : M.Domain → Prop} {l r : M.Domain → M.Domain}
    (index : Fseq_space_d J w w I)
variable {m v u c e o X H T V W : M.Domain} (np : Npair_d J w N)
    (zero : ∀ d, ¬ M.mem d z) (zw : M.mem z w)
variable {α β γ δ ε : M.Domain → M.Domain}
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))

variable {η : M.Domain} (ord : M.IsOrdinal η) (rank : M.IsSetFunctionFromTo J F R η)
    (eval : GhResponseTest Z w R θ P)
variable (cmp : GhBinaryTest Z w R θ (GhRankLt (M := M) η F))
variable (onto : ∀ i, M.mem i η → ∃ x, M.mem x R ∧ Rd_entry_d x i F)

variable {ρ h₀ : M.Domain}
    (tags : GhTags (M := M) R a b t u)
    (response : GhResponses (M := M) w R P)
    (emits : ∀ p y, Rd_entry_d p y D ↔ M.mem p R ∧ M.mem y R ∧ GhEmit Z w R a p y)

variable (runs : ∀ p y, M.mem p R → M.mem y R → ∀ i, Rd_entry_d y i F →
    ∀ E, GhCutEdges Z w R η F P a b t u i E →
      (Rd_entry_d p y U ↔ GhFiniteRun Z w R N D E z p y))

variable (less : GhBinaryTest Z w R θ (GhCutLess (M := M) η F o))

variable (series : ∀ i, M.mem i κ → GhBinaryTest Z w R θ (GhCutLess (M := M) η F i))
    (incl : M.MemberSubset κ η)

include real in
theorem gh_presented_of_pc (sub : M.MemberSubset A R)
    (pc : GhPointclass Z w R θ (fun p => M.mem p A)) : GhPresented Z w R θ A := by
  obtain ⟨E,yes,read⟩ := pc
  have er : M.MemberSubset E R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := yes
    exact fun p pe => ((law p).mp pe).1
  obtain rfl : A = E := Z.1.eq_of_same_members _ _ fun p =>
    ⟨fun pa => (read p (fn0_of_function_l K ((real.2 p).mp (sub p pa)))).mpr pa,
     fun pe => (read p (fn0_of_function_l K ((real.2 p).mp (er p pe)))).mp pe⟩
  exact yes

include real in
theorem gh_chart_column (inj : M.IsSetInjectionFromTo J H X η)
    (chart : GhProgramChart Z w R X H G U v L)
    (dx : M.mem d X) (di : Rd_entry_d d i H)
    (col : GhChartColumn (M := M) R L d A)
    (read : GhPointclass Z w R θ (fun p => GhMarkedRow Z w R G U v p i)) :
    GhPresented Z w R θ A := by
  refine gh_presented_of_pc Z real (fun p pa => ((col p).mp pa).1) (gh_pc_congr Z read ?_)
  intro p pf
  have pr := (real.2 p).mpr (fn0_function_l K pf)
  refine Iff.trans ?_ (col p).symm
  constructor
  · intro hit
    obtainₛ B,law := ⟪e ∈ X | ∃ j, rd_entry0_sat_l(e,j,H) ∧ GhMarkedRow(w,R,G,U,v,p,j)⟫
    exact ⟨pr,B,(chart p B).mpr ⟨pr,law⟩,(law d).mpr ⟨dx,i,di,hit⟩⟩
  · rintro ⟨_,B,pb,db⟩
    obtain ⟨_,j,dj,h⟩ := (((chart p B).mp pb).2 d).mp db
    obtain rfl := inj.1.1.2 _ _ _ di dj
    exact h

set_option maxHeartbeats 2100000 in
set_predicate GhPlainChart / ghPlainChart_m (w R θ X) in M using Z, J, Z.1 :=
  ⟪∃ L, Formula.satisfies_isFunction_iff(L) ∧
    (∀ A, A ⊆ X → ∃ p ∈ R, rd_entry0_sat_l(p,A,L)) ∧
    ∀ d ∈ X, ∀ A, (∀ p, p ∈ A ↔ p ∈ R ∧ ∃ B, rd_entry0_sat_l(p,B,L) ∧ d ∈ B) →
      GhPresented(w,R,θ,A)⟫

#print axioms gh_presented_of_pc
#print axioms gh_chart_column
end UltimateL.Intro.RankMarker
