import UltimateL_WoodinIssue30PointedOrders
/-!
# Issue 30: one generic filter, one path in a common further model

Even when the checked order is not that model's pointed order, old
stems still determine every digit of each path above it. The proof
does not assume upward absoluteness of pointedness on new reals.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


def issue30Chain {A B D : Structure.{0}} (u : FullMap A B) (v : FullMap B D) :
    FullMap A D where
  map t := v.map (u.map t)
  inj := v.inj.comp u.inj
  full a t := by
    apply (v.full _ _).trans
    constructor
    · rintro ⟨b,ba,rfl⟩
      obtain ⟨x,xa,rfl⟩ := (u.full a _).mp ba
      exact ⟨x,xa,rfl⟩
    · rintro ⟨x,xa,rfl⟩
      exact ⟨u.map x,u.mem.mpr xa,rfl⟩

variable {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)

theorem issue30_stem_image {p s : M.Domain} (st : Issue30Stem (M:=M) p s) :
    Issue30Stem (M:=N) (k.map p) (k.map s) := by
  refine ⟨k.mem.mpr st.1,?_⟩
  intro t tq
  obtain ⟨u,uq,rfl⟩ := (k.full _ _).mp tq
  exact (issue30_comp_image k).mp (st.2 u uq)

include ZN in
theorem issue30_unique_above_filter {w L P V : M.Domain} {τ : UnarySchema 3}
    (hw : M.IsOmega w) (sp : Fseq_space_d I w w L)
    (ord : Issue30Order (issue30PointedSchema τ) P V)
    {G : M.Domain → Prop} (gen : Generic_d M P V P G)
    {h g : N.Domain}
    (fh : Structure.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZN)) h (k.map w) (k.map w))
    (fg : Structure.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZN)) g (k.map w) (k.map w))
    (left : ∀ p, G p → Branch_d (k.map L) (k.map p) h)
    (right : ∀ p, G p → Branch_d (k.map L) (k.map p) g) : h = g := by
  have kw := image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP ZN) hw
  have kl := image_fseq_l Z ZN k.map k.inj k.full hw kw sp
  have shared i (iw : N.mem i (k.map w)) : ∃ j, Entry_d N i j h ∧ Entry_d N i j g := by
    obtain ⟨a,aw,rfl⟩ := (k.full _ _).mp iw
    obtain ⟨n,su,nw⟩ := hw.1.2 a aw
    obtain ⟨p,s,gp,sn,stem⟩ := issue30_dense_stem Z hw sp ord gen nw
    obtain ⟨b,_,ab⟩ := sn.2.2 a su.predecessor_mem
    have sl := k.mem.mpr ((sp s).mpr ⟨n,nw,sn⟩)
    have st := issue30_stem_image k stem
    have ls := issue30_branch_stem ZN kw kl sl st.2 fh (left p gp)
    have rs := issue30_branch_stem ZN kw kl sl st.2 fg (right p gp)
    have edge := (image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1 _ _ _).mp ab
    exact ⟨k.map b,issue30_entry_sub ls edge,issue30_entry_sub rs edge⟩
  apply Structure.IsSetRelation.eq_of_pairMember_iff ZN.1 fh.1.1 fg.1.1
  intro i b
  constructor
  · intro ib
    obtain ⟨j,hj,gj⟩ := shared i (fh.input_mem_of_pairMember ib)
    exact fh.1.2 _ _ _ hj ib ▸ gj
  · intro ib
    obtain ⟨j,hj,gj⟩ := shared i (fg.input_mem_of_pairMember ib)
    exact fg.1.2 _ _ _ gj ib ▸ hj

#print axioms issue30_unique_above_filter
end UltimateL.Intro.WeakCollapse
