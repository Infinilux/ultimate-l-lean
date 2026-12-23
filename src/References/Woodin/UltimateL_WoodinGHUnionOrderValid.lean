import UltimateL_WoodinGHUnionOrder

/-! Identify validity with the existence of an internal ordinal ranking, also in nonstandard models. -/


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

theorem gh_union_order_read (rank : GhUnionRanking Z w R P c η F)
    (xi : Rd_entry_d x i F) (yj : Rd_entry_d y j F) :
    GhUnionOrder Z w R P c x y ↔ M.mem i j :=
  (rank.2.2.2 _ (rank.2.1.input_mem_of_pairMember xi) _ (rank.2.1.input_mem_of_pairMember yj)).trans
    (gh_union_less_iff Z rank.2.1 xi yj)

include real in
set_option maxHeartbeats 2500000 in
theorem gh_union_rank_valid (rank : GhUnionRanking Z w R P c η F) :
    GhUnionOrderValid Z w R N P c := by
  have fn := rank.2.1
  refine ⟨?_,?_,?_⟩
  · intro a ar b br ab ba
    obtain ⟨i,ie,ai⟩ := fn.2.2 a ar
    obtain ⟨j,_,bj⟩ := fn.2.2 b br
    exact KP.mem_irrefl_d K i ((rank.1.mem ie).transitive _ ((gh_union_order_read Z rank bj ai).mp ba)
      i ((gh_union_order_read Z rank ai bj).mp ab))
  · intro a ar b br d dr h
    obtain ⟨i,ie,ai⟩ := fn.2.2 a ar
    obtain ⟨j,je,bj⟩ := fn.2.2 b br
    obtain ⟨k,ke,dk⟩ := fn.2.2 d dr
    have ik := (gh_union_order_read Z rank ai dk).mp h
    rcases rank.1.compare_eq_l Z.1 ie je with e|ij|ji
    · exact .inr ((gh_union_order_read Z rank bj dk).mpr (e ▸ ik))
    · exact .inl ((gh_union_order_read Z rank ai bj).mpr ij)
    exact .inr ((gh_union_order_read Z rank bj dk).mpr ((rank.1.mem ke).transitive _ ik j ji))
  rintro ⟨s,_,path⟩
  obtainₛ A,read := ⟪i ∈ η | ∃ n ∈ w, ∃ v ∈ R, GhUnpack(w,N,s,n,v) ∧ rd_entry0_sat_l(v,i,F)⟫
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨_,_,_,_,_,v,vr,_,get,_⟩ := path z zw
  obtain ⟨i,ie,vi⟩ := fn.2.2 v vr
  obtain ⟨j,ja,mn⟩ := KP.mem_minimal_exists_d K ⟨i,(read i).mpr ⟨ie,z,zw,v,vr,get,vi⟩⟩
  obtain ⟨_,n,nw,x,xr,row,xj⟩ := (read j).mp ja
  obtain ⟨m,mw,_,u,ur,y,yr,mu,ny,uy⟩ := path n nw
  obtain rfl := gh_unpack_unique Z real xr yr row ny
  obtain ⟨k,ke,uk⟩ := fn.2.2 u ur
  exact mn k ((read k).mpr ⟨ke,m,mw,u,ur,mu,uk⟩) ((gh_union_order_read Z rank uk xj).mp uy)

include real dc in
set_option maxHeartbeats 3500000 in
theorem gh_union_valid_rank (np : Npair_d J w N) (valid : GhUnionOrderValid Z w R N P c) :
    ∃ η F, GhUnionRanking Z w R P c η F := by
  obtainₛ L,_lr,le := ⟪a,b ∈ R | ¬ GhUnionOrder(w,R,P,c,b,a)⟫ using J
  obtainₛ D,_dr,lt := ⟪a,b ∈ R | GhUnionOrder(w,R,P,c,a,b)⟫ using J
  have strict a b : Rd_entry_d a b D ↔ Rd_entry_d a b L ∧ ¬ Rd_entry_d b a L := by
    refine (lt a b).trans (Iff.trans ?_ (and_congr (le a b) (not_congr (le b a))).symm)
    refine ⟨fun ⟨ar,br,ab⟩ => ⟨⟨ar,br,valid.1 a ar b br ab⟩,fun t => t.2.2 ab⟩,?_⟩
    rintro ⟨⟨ar,br,_⟩,no⟩
    exact ⟨ar,br,Classical.byContradiction fun h => no ⟨br,ar,h⟩⟩
  have trans a b d (ab : Rd_entry_d a b L) (bd : Rd_entry_d b d L) : Rd_entry_d a d L := by
    obtain ⟨ar,br,ba⟩ := (le _ _).mp ab
    obtain ⟨_,dr,db⟩ := (le _ _).mp bd
    exact (le _ _).mpr ⟨ar,dr,fun h => (valid.2.1 d dr b br a ar h).elim db ba⟩
  have total a b (ar : M.mem a R) (br : M.mem b R) : Rd_entry_d a b L ∨ Rd_entry_d b a L := by
    by_cases ba : GhUnionOrder Z w R P c b a
    · exact .inr ((le _ _).mpr ⟨br,ar,valid.1 b br a ar ba⟩)
    exact .inl ((le _ _).mpr ⟨ar,br,ba⟩)
  have wf : Wf_rel_d R D := by
    apply wf_of_no_desc_l Z dc
    intro h fn desc
    obtain ⟨s,sf,flat⟩ := real_sequence_flatten Z real np fn
    refine valid.2.2 ⟨s,(real.2 _).mpr (fn0_function_l K sf),?_⟩
    intro i iw
    obtain ⟨j,su,jw⟩ := real.1.1.2 i iw
    obtain ⟨u,ur,ju⟩ := fn.2.1 j jw
    obtain ⟨v,vr,iv⟩ := fn.2.1 i iw
    exact ⟨j,jw,su,u,ur,v,vr,flat _ _ ju,flat _ _ iv,((lt _ _).mp (desc i j v u su iv ju)).2.2⟩
  obtain ⟨η,F,ord,fn,onto,law⟩ := gh_ms_ordinal_of_preorder Z strict trans total wf
  refine ⟨η,F,ord,fn,onto,?_⟩
  intro a ar b br
  obtain ⟨i,ie,ai⟩ := fn.2.2 a ar
  obtain ⟨j,je,bj⟩ := fn.2.2 b br
  refine Iff.trans ?_ (gh_union_less_iff Z fn ai bj).symm
  constructor
  · intro ab
    have no := ((strict a b).mp ((lt _ _).mpr ⟨ar,br,ab⟩)).2
    rcases ord.compare_eq_l Z.1 ie je with e|ij|ji
    · exact (no ((law b a j i bj ai).mpr (.inl e.symm))).elim
    · exact ij
    exact (no ((law b a j i bj ai).mpr (.inr ji))).elim
  intro ij
  apply Classical.byContradiction
  intro neg
  rcases (law b a j i bj ai).mp ((le b a).mpr ⟨br,ar,neg⟩) with e|ji
  · exact KP.mem_irrefl_d K i (e ▸ ij)
  exact KP.mem_irrefl_d K j ((ord.mem je).transitive _ ij j ji)

#print axioms gh_union_order_read
#print axioms gh_union_rank_valid
#print axioms gh_union_valid_rank
end UltimateL.Intro.RankMarker
