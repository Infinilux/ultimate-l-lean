import UltimateL_WoodinGHSeedIntersection

/-! The old field is closed under an intersection whenever the image of the
index family gains no new members. A source injection into a fixed index set suffices. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable (seed : GhSeedPoint (M:=M) C f p s H)

include hw map rc tt seed in
set_option maxHeartbeats 3000000 in
theorem gh_seed_exact (rr : Rd_entry_d R R' f) (rh : M.MemberSubset R H)
    (onto : ∀ t, M.mem t R' → ∃ A, M.mem A R ∧ Rd_entry_d A t f) :
    ∃ D, M.mem D H ∧ ∀ x, M.mem x D ↔ M.mem x p ∧ ∀ A, M.mem A R → M.mem x A := by
  have copy := seed
  obtain ⟨p',pc,pp,sp,_,tr⟩ := copy
  have fn := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  obtain ⟨D,dc',law⟩ := gh_seed_intersection Z rc pc (fn.input_mem_of_pairMember rr)
  obtain ⟨D',_,dd⟩ := fn.2.2 D dc'
  refine ⟨D,(gh_seed_read Z map seed dd (fun x hx => ((law x).mp hx).1)).mpr ?_,law⟩
  let ρ (p R D : M.Domain) : Env M 3 := ⟨fun i => [p,R,D].get i,fun _ => p⟩
  let ψ : Formula 1 4 :=
    .imp (Formula.forallMem (.bound 2) (.mem (.bound 1) .newest)) (.mem .newest (.bound 3))
  have test := gh_seed_all Z hw map tt ψ ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,⟨rfl,rfl⟩⟩
    (.imp (.forallMem _ (.mem ..)) (.mem ..)) (ρ p R D) (ρ p' R' D')
    (Fin.cases pp (Fin.cases rr (Fin.cases dd (fun i => i.elim0)))) 0
  simp only [ψ,Formula.satisfies_imp_iff,Formula.satisfies_forallMem_iff,
    Formula.satisfies_mem_iff] at test
  apply test.mp (fun a ap all => (law a).mpr ⟨ap,all⟩) s sp
  intro t ht
  obtain ⟨A,ar,at'⟩ := onto t ht
  exact (gh_seed_read Z map seed at' ((tr A).mp (rh A ar)).2.1).mp (rh A ar)

include hw map rc tt seed in
theorem gh_seed_inter (rc' : M.mem R C) (rh : M.MemberSubset R H)
    (aa : Rd_entry_d A A f) (fixed : ∀ i, M.mem i A → Rd_entry_d i i f)
    (ec : M.mem e C) (inj : M.IsSetInjectionFromTo J e R A) :
    ∃ D, M.mem D H ∧ ∀ x, M.mem x D ↔ M.mem x p ∧ ∀ X, M.mem X R → M.mem x X := by
  obtain ⟨R',_,rr⟩ := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1.2.2 R rc'
  exact gh_seed_exact Z hw map rc tt seed rr rh (gh_step_onto Z hw map tt rr aa fixed ec inj)

#print axioms gh_seed_exact
#print axioms gh_seed_inter
end UltimateL.Intro.RankMarker
