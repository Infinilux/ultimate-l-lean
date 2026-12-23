import UltimateL_WoodinGHMovingAnchor

/-! In an initialized assignment the distinguished entry is a real
and all other entries are ordinals. Swapping the candidate real does
not change the atomic diagram of these entries. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}

include Z in
theorem gh_moving_real (real : Baire_d J w R) (xr : M.mem x R) :
    ¬ M.IsOrdinal x ∧ ∀ p, M.mem p x → ¬ M.IsOrdinal p := by
  have fn := (real.2 x).mp xr
  have bad (p) (px : M.mem p x) (ord : M.IsOrdinal p) : False := by
    obtain ⟨a,b,pair⟩ := fn.1.1 p px
    obtain ⟨s,t,one,two,outer⟩ := (show KPair_d M p a b from pair)
    have ap := ord.transitive s ((outer s).mpr (.inl rfl)) a ((one a).mpr rfl)
    apply KP.mem_irrefl_d K a
    rcases (outer a).mp ap with rfl|rfl
    · exact (one _).mpr rfl
    exact (two _).mpr (.inl rfl)
  refine ⟨?_,bad⟩
  intro ord
  obtain ⟨e,_,ew⟩ := real.1.1.1
  obtain ⟨_,_,p,_,px⟩ := fn.2.2 e ew
  exact bad p px (ord.mem px)

include hw in
set_option maxHeartbeats 2200000 in
theorem gh_moving_coordinates
    (left : GhExitTape Z w q x α U m F k g) (right : GhExitTape Z w q y β V m F k h)
    (ia : Rd_entry_d i a g) (ib : Rd_entry_d i b h) :
    (a = x ∧ b = y) ∨ (a = b ∧ M.IsOrdinal a) := by
  obtain ⟨_,_,_,e,_,s,n,f,_,pq,_,seq,zero,_,par,fill,up,_⟩ := left
  obtain ⟨_,_,_,e',_,s',n',f',_,pq',_,seq',zero',_,par',fill',up',_⟩ := right
  obtain ⟨_,rfl⟩ := oc_pair_injective_l J Z pq pq'
  obtain rfl := oc_seq_injective_l J Z hw seq seq'
  obtain rfl := Z.1.eq_of_same_members e e' fun j => iff_of_false (zero j) (zero' j)
  obtain rfl := Z.1.eq_of_same_members n n' fun j => (par.2.1 j).trans (par'.2.1 j).symm
  obtain rfl := senv_fill_unique_l J Z.1 fill fill'
  rcases (up.2 i a).mp ia with ⟨rfl,rfl⟩|⟨ne,af⟩
  · exact .inl ⟨rfl,((up'.2 _ b).mp ib).elim And.right (fun h => (h.1 rfl).elim)⟩
  have bf := ((up'.2 i b).mp ib).elim (fun h => (ne h.1).elim) And.right
  obtain ⟨o,empty,ow⟩ := hw.1.1
  have eo := Z.1.eq_of_same_members e o fun j => iff_of_false (zero j) (empty j)
  have eq : a = b := by
    rcases ((fill.2 i a).mp af).2 with ⟨hi,ha⟩|⟨hi,ha⟩ <;>
      rcases ((fill.2 i b).mp bf).2 with ⟨hj,hb⟩|⟨hj,hb⟩
    · exact par.1.2 i a b ha hb
    · exact (hj hi).elim
    · exact (hi hj).elim
    exact ha.trans hb.symm
  refine .inr ⟨eq,?_⟩
  rcases ((fill.2 i a).mp af).2 with ⟨_,sa⟩|⟨_,ha⟩
  · obtain ⟨l,_,_,vals,_⟩ := seq
    exact vals.2 i ((vals.1.2.2 i).mpr ⟨a,sa⟩) a sa
  exact ha.symm ▸ (hw.isOrdinal K).mem (eo.symm ▸ ow)

include Z in
theorem gh_moving_diagram (real : Baire_d J w L) (xr : M.mem x L) (yr : M.mem y L)
    (left : GhExitTape Z w q x α U m F k g) (right : GhExitTape Z w q y β V m F k h)
    (ia : Rd_entry_d i a g) (ib : Rd_entry_d i b h)
    (jc : Rd_entry_d j c g) (jd : Rd_entry_d j d h) :
    (a = c ↔ b = d) ∧ (M.mem a c ↔ M.mem b d) := by
  obtain ⟨nx,mx⟩ := gh_moving_real Z real xr
  obtain ⟨ny,my⟩ := gh_moving_real Z real yr
  rcases gh_moving_coordinates Z real.1 left right ia ib with ⟨rfl,rfl⟩|⟨rfl,oa⟩ <;>
    rcases gh_moving_coordinates Z real.1 left right jc jd with ⟨rfl,rfl⟩|⟨rfl,oc⟩
  · exact ⟨iff_of_true rfl rfl,iff_of_false (KP.mem_irrefl_d K _) (KP.mem_irrefl_d K _)⟩
  · exact ⟨iff_of_false (fun e => nx (e.symm ▸ oc)) (fun e => ny (e.symm ▸ oc)),
      iff_of_false (fun m => nx (oc.mem m)) (fun m => ny (oc.mem m))⟩
  · exact ⟨iff_of_false (fun e => nx (e ▸ oa)) (fun e => ny (e ▸ oa)),
      iff_of_false (fun m => mx _ m oa) (fun m => my _ m oa)⟩
  exact ⟨Iff.rfl,Iff.rfl⟩

#print axioms gh_moving_real
#print axioms gh_moving_coordinates
#print axioms gh_moving_diagram
end UltimateL.Intro.RankMarker
