import UltimateL_WoodinGHPresentedAdjunction

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g P T F : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)
    {rel rule : M.Domain → M.Domain → Prop} {u : M.Domain → M.Domain}
    (wf : Wc_map_d R P T F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (rel a b ↔ M.mem x y))
    (sub : ∀ k, M.mem k R → M.MemberSubset (u k) T)
    (read : ∀ k b y, M.mem k R → Rd_entry_d b y F → (rule k b ↔ M.mem y (u k)))

include Z wf edge sub read in
theorem gh_adj_rep_iff {k a z : M.Domain} (kr : M.mem k R) (az : Rd_entry_d a z F) :
    GhAdjRep (M := M) R rel rule k a ↔ u k = z := by
  constructor
  · intro h
    apply Z.1.eq_of_same_members
    intro v
    constructor
    · intro mem
      obtain ⟨b,br,bv⟩ := wf.onto v (sub k kr v mem)
      exact (edge b a v z bv az).mp ((h b br).mpr ((read k b v kr bv).mpr mem))
    · intro mem
      obtain ⟨b,br,bv⟩ := wf.onto v (wf.transitive z (wf.function.bound_l az).2 v mem)
      exact (read k b v kr bv).mp ((h b br).mp ((edge b a v z bv az).mpr mem))
  · intro eq b br
    obtain ⟨v,_,bv⟩ := wf.function.2.1 b br
    simpa [eq] using (edge b a v z bv az).trans (eq ▸ (read k b v kr bv)).symm

def GhAdjValue (F : M.Domain) (family : M.Domain → M.Domain) : Bool → M.Domain → M.Domain → Prop
  | false, a, z => Rd_entry_d a z F
  | true, a, z => z = family a

include Z wf edge sub read in
theorem gh_adj_edge_iff {a b z y : M.Domain} (ar : M.mem a R) (br : M.mem b R)
    (i j : Bool) (av : GhAdjValue (M := M) F u i a z) (bv : GhAdjValue (M := M) F u j b y) :
    GhAdjEdge (M := M) R rel rule i j a b ↔ M.mem z y := by
  cases i <;> cases j
  · exact edge a b z y av bv
  · change y = u b at bv; subst y; exact read b a z br av
  · change z = u a at av; subst z
    constructor
    · rintro ⟨v,vr,h,r⟩
      obtain ⟨p,_,vp⟩ := wf.function.2.1 v vr
      have eq := (gh_adj_rep_iff Z wf edge sub read ar vp).mp h
      exact eq ▸ (edge v b p y vp bv).mp r
    · intro m
      obtain ⟨v,vr,va⟩ := wf.onto (u a) (wf.transitive y (wf.function.bound_l bv).2 (u a) m)
      exact ⟨v,vr,(gh_adj_rep_iff Z wf edge sub read ar va).mpr rfl,(edge v b (u a) y va bv).mpr m⟩
  · change z = u a at av; change y = u b at bv; subst z; subst y
    constructor
    · rintro ⟨v,vr,h,r⟩
      obtain ⟨p,_,vp⟩ := wf.function.2.1 v vr
      have eq := (gh_adj_rep_iff Z wf edge sub read ar vp).mp h
      exact eq ▸ (read b v p br vp).mp r
    · intro m
      obtain ⟨v,vr,va⟩ := wf.onto (u a) (sub b br (u a) m)
      exact ⟨v,vr,(gh_adj_rep_iff Z wf edge sub read ar va).mpr rfl,(read b v (u a) br va).mpr m⟩

include real ad dc th idx wf edge sub read in
set_option maxHeartbeats 1400000 in
theorem gh_adjoin_subset_family_exact (er : GhBinaryTest Z w R θ rel) (pr : GhBinaryTest Z w R θ rule) :
    ∃ X, GhPresented Z w R θ X ∧ ∀ (i j : Bool) p q a b c z y, M.mem p R → M.mem q R →
      GhCodePair w f g p (ghAnchorTag (M := M) f g i) a →
      GhCodePair w f g q (ghAnchorTag (M := M) f g j) b → GhCodePair w f g a b c →
      GhAdjValue (M := M) F u i p z → GhAdjValue (M := M) F u j q y → (M.mem c X ↔ M.mem z y) := by
  obtain ⟨X,xp,xr⟩ := gh_adjoin_family_word_code Z real ad dc th idx (rel := rel) (test := rule) @er @pr
  have rf t (tr : M.mem t R) := fn0_of_function_l K ((real.2 t).mp tr)
  have tag : ∀ i : Bool, Fn0_d w w (ghAnchorTag (M := M) f g i) := by
    intro i; cases i <;> first | exact idx.fst | exact idx.snd
  have ne := gh_index_distinct Z real.1 idx
  have tinj : Function.Injective (ghAnchorTag (M := M) f g) := by
    intro i j h
    cases i <;> cases j <;> first | rfl | exact (ne h).elim | exact (ne h.symm).elim
  refine ⟨X,xp,?_⟩
  intro i j p q a b c z y pr' qr pa pb pc pv qv
  rw [xr a b c ((real.2 a).mpr (fn0_function_l K pa.1)) ((real.2 b).mpr (fn0_function_l K pb.1)) pc]
  have ev := gh_adj_edge_iff Z wf edge sub read pr' qr i j pv qv
  constructor
  · rintro ⟨i',j',u',ur,v',vr,pu,pv',e⟩
    obtain ⟨rfl,ie⟩ := gh_codePair_inj Z idx (rf p pr') (tag i) (rf u' ur) (tag i') pa pu
    obtain ⟨rfl,je⟩ := gh_codePair_inj Z idx (rf q qr) (tag j) (rf v' vr) (tag j') pb pv'
    cases tinj ie; cases tinj je
    exact ev.mp e
  · exact fun e => ⟨i,j,p,pr',q,qr,pa,pb,ev.mpr e⟩

#print axioms gh_adjoin_subset_family_exact
end UltimateL.Intro.RankMarker
