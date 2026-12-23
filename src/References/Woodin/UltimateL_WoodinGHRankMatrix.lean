import UltimateL_WoodinGHRankIncidence
import UltimateL_WoodinGHDiffuseTower

/-! Code the power set of all finite words by marked rows of a presented prewellordering. -/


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

variable (bij : M.IsSetBijectionFromTo J H D η) (lifted : GhLiftedRank Z w R η F G)
    (binary : GhBinaryTest Z w R θ (fun p y => Rd_entry_d p y U))
    (coverRows : ∀ A, (∀ i, M.mem i η → ∃ x, M.mem x R ∧ M.mem x A ∧ Rd_entry_d x i G) →
      GhCoverGoal (M := M) R η G U A)
    (ar : M.mem a R) (br : M.mem b R) (ne : a ≠ b)

include real in
theorem gh_word_bijection (inf : M.IsInfiniteCardinal J w κ) (space : Fseq_space_d J w κ D) :
    M.Equinumerous J D κ := by
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨m,s,mw⟩ := real.1.1.2 z zw
  obtain ⟨Y,all⟩ := ZF.exists_functionSpace Z J m κ
  obtainₛ (point) t,ft,read := ⟪a ∈ κ ↦ b ∈ D | GhConstantWord(m,Y,a,b)⟫ using J
  case value =>
    intro a ha
    obtain ⟨b,bf,law⟩ := fn0_constant_l K (A := m) ha
    have by' := (all b).mpr (fn0_function_l K bf)
    refine ⟨b,(space b).mpr ⟨m,mw,fn0_function_l K bf⟩,⟨by',law⟩,?_⟩
    rintro c ⟨cy,law'⟩
    apply bf.ext_l Z.1 (fn0_of_function_l K ((all c).mp cy))
    exact fun i hi => ⟨a,(law i a).mpr ⟨hi,rfl⟩,(law' i a).mpr ⟨hi,rfl⟩⟩
  have bound := ZF.fseq_bound_l J Z real.1 inf
    (ZF.exists_inclusionInjection Z J (fun x (h : M.mem x κ) => h)) space
  refine ZF.equinumerous_of_cardinalLessOrEqual Z J bound ⟨t,ft,?_⟩
  intro i j b ib jb
  exact ((((read j b).mp jb).2.2 z i).mp
    ((((read i b).mp ib).2.2 z i).mpr ⟨s.predecessor_mem,rfl⟩)).2

include real ad dc th ord rank cmp onto in
theorem gh_rank_matrix (space : Fseq_space_d J w P D) (eq : M.Equinumerous J D η) :
    GhMatrix Z w R θ P := by
  obtain ⟨H,bijection⟩ := eq
  obtain ⟨l,r,coord,spl⟩ := gh_coordinates_split Z real
  obtain ⟨G,lift⟩ := gh_rank_lift Z real coord spl rank onto
  have compareG : GhBinaryTest Z w R θ (GhRankLt (M := M) η G) := gh_pc_lifted_rank Z real coord spl cmp lift
  obtain ⟨U,op,cover⟩ := gh_pc_coding Z real ad dc th ord lift.1 compareG lift.2.1
  obtain ⟨a,b,_,_,tags⟩ := gh_tags Z real
  obtain ⟨L,lf,law⟩ := gh_program_chart Z w R D H G U a
  obtain ⟨Y,inc,pres⟩ := gh_rank_incidence Z real ad dc th coord spl ord bijection lift op compareG law
  exact ⟨D,L,Y,space,lf,gh_program_onto Z real bijection lift cover tags.ar tags.br tags.ab law,inc,pres⟩

#print axioms gh_word_bijection
#print axioms gh_rank_matrix
end UltimateL.Intro.RankMarker
