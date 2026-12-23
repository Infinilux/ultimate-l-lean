import UltimateL_WoodinGHPointComparison

/-! The single relation supplied by the coding lemma itself has a homogeneous presentation. -/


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

include real in
theorem gh_pc_restrict {rel : M.Domain → M.Domain → Prop}
    (read : ∀ x y, Rd_entry_d x y H ↔ M.mem x R ∧ M.mem y R ∧ rel x y)
    (yes : GhBinaryTest Z w R θ rel) : GhBinaryTest Z w R θ (fun x y => Rd_entry_d x y H) := by
  intro α β na nb
  apply gh_pc_congr Z (yes na nb)
  intro x xf
  have ar := (real.2 _).mpr (fn0_function_l K (na.2.2 x xf))
  have br := (real.2 _).mpr (fn0_function_l K (nb.2.2 x xf))
  exact ((read _ _).trans ((and_iff_right ar).trans (and_iff_right br))).symm

include real ad dc th coord spl top ord rank eval cmp in
set_option maxHeartbeats 1800000 in
theorem gh_pc_programs (a b t u : M.Domain) :
    ∃ U, GhPrograms Z w R η F P a b t u U ∧ GhBinaryTest Z w R θ (fun p y => Rd_entry_d p y U) := by
  obtainₛ D,_dr,d := ⟪p,y ∈ R | GhEmit(w,R,a,p,y)⟫ using J
  obtainₛ E,_er,e := ⟪p,q ∈ R | GhGo(w,R,η,F,P,a,b,t,u,p,q)⟫ using J
  have base : GhBinaryTest Z w R θ (fun p y => Rd_entry_d p y D) :=
    gh_pc_restrict Z real d (gh_pc_emit Z real ad dc th coord spl top a)
  have edge : GhBinaryTest Z w R θ (fun p y => Rd_entry_d p y E) :=
    gh_pc_restrict Z real e (gh_pc_go Z real ad dc th coord spl top ord rank eval cmp a b t u)
  obtain ⟨U,h,test⟩ := gh_pc_program_rows Z real ad dc th coord top base edge
  refine ⟨U,fun p y pr yr => (h p y pr yr).trans (or_congr
    ⟨fun m => ((d p y).mp m).2.2,fun m => (d p y).mpr ⟨pr,yr,m⟩⟩ ?_),test⟩
  exact ⟨fun ⟨q,qr,g,r⟩ => ⟨q,qr,((e p q).mp g).2.2,r⟩,
    fun ⟨q,qr,g,r⟩ => ⟨q,qr,(e p q).mpr ⟨pr,qr,g⟩,r⟩⟩

include real ad dc th ord rank cmp onto in
theorem gh_pc_coding :
    ∃ U, GhBinaryTest Z w R θ (fun p y => Rd_entry_d p y U) ∧
      ∀ A, (∀ i, M.mem i η → ∃ x, M.mem x R ∧ M.mem x A ∧ Rd_entry_d x i F) →
        GhCoverGoal (M := M) R η F U A := by
  obtain ⟨l,r,coord,spl⟩ := gh_coordinates_split Z real
  have top := gh_pc_true Z real ad dc th (cmp coord.1 coord.2.1)
  obtain ⟨P,resp,ev⟩ := gh_pc_responses Z real ad dc th top
  obtain ⟨a,b,t,u,tags⟩ := gh_tags Z real
  obtain ⟨U,prog,test⟩ := gh_pc_programs Z real ad dc th coord spl top ord rank ev cmp a b t u
  have ops := gh_program_ops Z real tags resp prog ord rank.1.2 onto
  exact ⟨U,test,fun _ hit => gh_cover_of_ops Z real ord ops hit ad⟩

#print axioms gh_pc_restrict
#print axioms gh_pc_programs
#print axioms gh_pc_coding
end UltimateL.Intro.RankMarker
