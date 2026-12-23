import UltimateL_WoodinGHUnionOrderSound

/-! Every true inequality has a real certificate. Match equal ranks up to the target and send all higher ranks to its endpoint. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

variable (left : GhUnionRanking Z w R P d η F) (right : GhUnionRanking Z w R P e ν G)
    (cover : GhUnionPairCover Z w R P H)

include left right cover in
set_option maxHeartbeats 3000000 in
theorem gh_union_compare_iff (dr : M.mem d R) (xi : Rd_entry_d x i F) (yj : Rd_entry_d y j G) :
    GhUnionCompare Z w R P H d e x y ↔ M.mem i j := by
  refine ⟨gh_union_compare_sound Z left right xi yj,?_⟩
  intro ij
  have jn := right.2.1.output_mem_of_pairMember yj
  have oj := right.1.mem jn
  obtainₛ A,_rel,law := ⟪a,b ∈ R | ∃ k m, rd_entry0_sat_l(a,k,F) ∧ rd_entry0_sat_l(b,m,G) ∧
    ((k ∈ j ∧ GhEqual(k,m)) ∨ (k ∉ j ∧ GhEqual(j,m)))⟫ using J
  have all k (ke : M.mem k η) : ∃ a, M.mem a R ∧ Rd_entry_d a k F ∧
      ∃ b, M.mem b R ∧ Rd_entry_d a b A := by
    obtain ⟨a,ar,ak⟩ := left.2.2.1 _ ke
    refine ⟨a,ar,ak,?_⟩
    by_cases kj : M.mem k j
    · obtain ⟨b,br,bk⟩ := right.2.2.1 k (right.1.transitive _ jn _ kj)
      exact ⟨b,br,(law _ _).mpr ⟨ar,br,k,k,ak,bk,.inl ⟨kj,rfl⟩⟩⟩
    have yr := right.2.1.input_mem_of_pairMember yj
    exact ⟨y,yr,(law _ _).mpr ⟨ar,yr,k,j,ak,yj,.inr ⟨kj,rfl⟩⟩⟩
  obtain ⟨p,pr,safe,hits⟩ := cover _ dr _ _ left A all
  have response z v k m (zk : Rd_entry_d z k F) (vm : Rd_entry_d v m G)
      (km : M.mem k m) (kj : M.mem k j) : GhUnionResponse Z w R P H d e p z v := by
    obtain ⟨a,ar,ak,b,br,link⟩ := hits k (left.2.1.output_mem_of_pairMember zk)
    obtain ⟨_,_,n,o,an,bo,eq⟩ := (law _ _).mp (safe _ _ ar br link)
    obtain rfl := left.2.1.1.2 _ _ _ ak an
    obtain rfl := (eq.resolve_right (fun h => h.1 kj)).2
    exact ⟨a,ar,b,br,link,fun ax => KP.mem_irrefl_d K k ((gh_union_order_read Z left ak zk).mp ax),
      (gh_union_order_read Z right bo vm).mpr km⟩
  refine ⟨p,pr,response x y i j xi yj ij ij,?_⟩
  intro a ar b br link low z zr past
  obtain ⟨_,_,k,m,ak,bm,eq⟩ := (law _ _).mp (safe a b ar br link)
  have mj := (gh_union_order_read Z right bm yj).mp low
  obtain rfl := (eq.resolve_right (fun h => KP.mem_irrefl_d K j (h.2.symm ▸ mj))).2
  obtain ⟨n,_,zn⟩ := left.2.1.2.2 z zr
  have nk := (gh_union_order_read Z left zn ak).mp past
  exact response _ _ _ _ zn bm nk (oj.transitive _ mj _ nk)

#print axioms gh_union_compare_iff
end UltimateL.Intro.RankMarker
