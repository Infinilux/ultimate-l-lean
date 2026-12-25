import UltimateL_WoodinIssue30TreeCopy
/-!
# Issue 30: pointedness of a shared tree across equal real domains

The universal quantifier over real branches is transferred via
the common old real domain, not via all reals of the target.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


open Relative
variable {N : Structure.{0}} (ZN : N.Models ZF) (d : FullMap M N)
  {w L : M.Domain} (hw : M.IsOmega w) (sp : Fseq_space_d I w w L)
  (ψ : Rt_form_m 4)
local_alias "τ" => issue30FiniteSchema ψ

theorem issue30_tree_image {p : M.Domain} :
    Tree_d L p ↔ Tree_d (d.map L) (d.map p) := by
  have sub := @image_subset_iff_l M N d.map d.inj d.full
  constructor
  · rintro ⟨pl,closed⟩
    refine ⟨(@sub _ _).mpr pl,?_⟩
    intro s ps t tl ts
    obtain ⟨x,xp,rfl⟩ := (d.full _ _).mp ps
    obtain ⟨y,yl,rfl⟩ := (d.full _ _).mp tl
    exact d.mem.mpr (closed x xp y yl ((@sub _ _).mp ts))
  · rintro ⟨pl,closed⟩
    exact ⟨(@sub _ _).mp pl,fun s ps t tl ts =>
      d.mem.mp (closed _ (d.mem.mpr ps) _ (d.mem.mpr tl) ((@sub _ _).mpr ts))⟩

include hw sp ZN
theorem issue30_tree_read_image {p h : M.Domain} :
    Issue30TreeRead τ w L p h ↔
      Issue30TreeRead τ (d.map w) (d.map L) (d.map p) (d.map h) := by
  have sub := @image_subset_iff_l M N d.map d.inj d.full
  have run := @issue30_run_image M Z N ZN d w L hw sp ψ
  constructor
  · rintro ⟨e,ew,a,al,ah,co,read⟩
    refine ⟨d.map e,d.mem.mpr ew,d.map a,d.mem.mpr al,(@sub _ _).mpr ah,?_,?_⟩
    · intro t tp
      obtain ⟨s,sp',rfl⟩ := (d.full _ _).mp tp
      exact (issue30_comp_image d).mp (co s sp')
    · intro t tl at'
      obtain ⟨s,sl,rfl⟩ := (d.full _ _).mp tl
      obtain ⟨b,bw,out,only,one,zero⟩ := read s sl ((issue30_comp_image d).mpr at')
      refine ⟨d.map b,d.mem.mpr bw,run.mp out,?_,
        (issue30_one_image Z ZN d).symm.trans (one.trans d.mem.symm),
        (issue30_zero_image d).symm.trans (zero.trans (not_congr d.mem.symm))⟩
      intro c cw hit
      obtain ⟨l,lw,rfl⟩ := (d.full _ _).mp cw
      exact congrArg d.map (only l lw (run.mpr hit))
  · rintro ⟨e,ew,a,al,ah,co,read⟩
    obtain ⟨i,iw,rfl⟩ := (d.full _ _).mp ew
    obtain ⟨u,ul,rfl⟩ := (d.full _ _).mp al
    refine ⟨i,iw,u,ul,(@sub _ _).mp ah,
      fun s ps => (issue30_comp_image d).mpr (co _ (d.mem.mpr ps)),?_⟩
    intro s sl us
    obtain ⟨b,bw,out,only,one,zero⟩ := read _ (d.mem.mpr sl) ((issue30_comp_image d).mp us)
    obtain ⟨l,lw,rfl⟩ := (d.full _ _).mp bw
    exact ⟨l,lw,run.mpr out,fun c cw hit => d.inj (only _ (d.mem.mpr cw) (run.mp hit)),
      (issue30_one_image Z ZN d).trans (one.trans d.mem),
      (issue30_zero_image d).trans (zero.trans (not_congr d.mem))⟩

variable {V : Structure.{0}} (ZV : V.Models ZF) (e : FullMap V N)
  {v T : V.Domain} (hv : V.IsOmega v) (fs : Fseq_space_d (kp_pair_l (ZF.modelsKP ZV)) v v T)
include hv fs

set_option maxHeartbeats 1300000 in
theorem issue30_pointed_common {R : M.Domain} {Q : V.Domain}
    (real : Baire_d I w R) (other : Baire_d (kp_pair_l (ZF.modelsKP ZV)) v Q)
    (common : d.map R = e.map Q) {p : M.Domain} {q : V.Domain} (peq : d.map p = e.map q)
    (pt : Issue30Pointed Z τ w L p) : Issue30Pointed ZV τ v T q := by
  obtain ⟨ew,el⟩ := issue30_same_words Z ZN d hw sp ZV e hv fs
  have words := (issue30_tree_image d).mp pt.1.1
  rw [peq,el] at words
  have branch {h : M.Domain} {g : V.Domain} (hg : d.map h = e.map g) :
      Branch_d L p h ↔ Branch_d T q g := by
    apply (issue30_branch_image d).trans
    rw [peq,el,hg]
    exact (issue30_branch_image e).symm
  have lift {h : M.Domain} (fh : Structure.IsSetFunctionFromTo I h w w) :
      ∃ g, Structure.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZV)) g v v ∧ d.map h = e.map g := by
    have hr := d.mem.mpr ((real.2 _).mpr fh)
    rw [common] at hr
    obtain ⟨g,gq,eq⟩ := (e.full _ _).mp hr
    exact ⟨g,(other.2 g).mp gq,eq.symm⟩
  refine ⟨⟨(issue30_tree_image e).mpr words,?_,?_⟩,?_⟩
  · obtain ⟨s,ps⟩ := pt.1.2.1
    have dp := d.mem.mpr ps
    rw [peq] at dp
    obtain ⟨t,tq,_⟩ := (e.full _ _).mp dp
    exact ⟨t,tq⟩
  · intro t tq
    have eq := e.mem.mpr tq
    rw [← peq] at eq
    obtain ⟨s,ps,st⟩ := (d.full _ _).mp eq
    obtain ⟨h,k,fh,fk,bh,bk,sh,sk,ne⟩ := pt.1.2.2 s ps
    obtain ⟨g,fg,hg⟩ := lift fh
    obtain ⟨r,fr,kr⟩ := lift fk
    have tg := (image_subset_iff_l d.map d.inj d.full).mpr sh
    have tr := (image_subset_iff_l d.map d.inj d.full).mpr sk
    rw [st,hg] at tg
    rw [st,kr] at tr
    exact ⟨g,r,fg,fr,(branch hg).mp bh,(branch kr).mp bk,
      (image_subset_iff_l e.map e.inj e.full).mp tg,(image_subset_iff_l e.map e.inj e.full).mp tr,
      fun same => ne (d.inj (hg.trans ((congrArg e.map same).trans kr.symm)))⟩
  · intro g fg bg
    have gq := e.mem.mpr ((other.2 _).mpr fg)
    rw [← common] at gq
    obtain ⟨h,hr,hg⟩ := (d.full _ _).mp gq
    have out := (issue30_tree_read_image Z ZN d hw sp ψ).mp
      (pt.2 h ((real.2 h).mp hr) ((branch hg).mpr bg))
    rw [ew,el,peq,hg] at out
    exact (issue30_tree_read_image ZV ZN e hv fs ψ).mpr out

theorem issue30_pointed_orders {R P U : M.Domain} {Q A B : V.Domain}
    (real : Baire_d I w R) (other : Baire_d (kp_pair_l (ZF.modelsKP ZV)) v Q)
    (common : d.map R = e.map Q)
    (left : Issue30Order (issue30PointedSchema τ) P U)
    (right : Issue30Order (issue30PointedSchema τ) A B) :
    d.map P = e.map A ∧ d.map U = e.map B := by
  obtain ⟨lp,lu⟩ := issue30_order_reads Z hw sp left
  obtain ⟨ra,rb⟩ := issue30_order_reads ZV hv fs right
  have same : d.map P = e.map A := by
    apply ZN.1.eq_of_same_members
    intro x
    constructor
    · intro xp
      obtain ⟨p,pp,rfl⟩ := (d.full _ _).mp xp
      have pt := (lp _).mp pp
      obtain ⟨q,eq⟩ := issue30_pointed_copy Z ZN d hw sp ψ ZV e hv fs real common pt
      rw [eq]
      exact e.mem.mpr ((ra q).mpr
        (issue30_pointed_common Z ZN d hw sp ψ ZV e hv fs real other common eq pt))
    · intro xa
      obtain ⟨q,qa,rfl⟩ := (e.full _ _).mp xa
      have pt := (ra _).mp qa
      obtain ⟨p,eq⟩ := issue30_pointed_copy ZV ZN e hv fs ψ Z d hw sp other common.symm pt
      rw [eq]
      exact d.mem.mpr ((lp p).mpr
        (issue30_pointed_common ZV ZN e hv fs ψ Z d hw sp other real common.symm eq pt))
  refine ⟨same,?_⟩
  apply Structure.IsSetRelation.eq_of_pairMember_iff ZN.1
    (issue30_relation_image Z ZN d (R:=U) left.2.2.1)
    (issue30_relation_image ZV ZN e (R:=B) right.2.2.1)
  intro x y
  constructor
  · intro xy
    obtain ⟨p,q,pq,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 d.map d.inj d.full xy
    obtain ⟨pp,qp,sub⟩ := (lu p q).mp pq
    have ap := d.mem.mpr pp
    have aq := d.mem.mpr qp
    rw [same] at ap aq
    obtain ⟨a,aa,ea⟩ := (e.full _ _).mp ap
    obtain ⟨b,ba,eb⟩ := (e.full _ _).mp aq
    rw [← ea,← eb]
    apply (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP ZV)) ZN.1 _ _ _).mp
    refine (rb _ _).mpr ⟨aa,ba,(image_subset_iff_l e.map e.inj e.full).mp ?_⟩
    rw [ea,eb]
    exact (image_subset_iff_l d.map d.inj d.full).mpr sub
  · intro xy
    obtain ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP ZV) ZN.1 e.map e.inj e.full xy
    obtain ⟨aa,ba,sub⟩ := (rb a b).mp ab
    have ap := e.mem.mpr aa
    have aq := e.mem.mpr ba
    rw [← same] at ap aq
    obtain ⟨p,pp,dp⟩ := (d.full _ _).mp ap
    obtain ⟨q,qp,dq⟩ := (d.full _ _).mp aq
    rw [← dp,← dq]
    apply (image_entry_iff_l d.map d.inj d.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1 _ _ _).mp
    refine (lu _ _).mpr ⟨pp,qp,(image_subset_iff_l d.map d.inj d.full).mp ?_⟩
    rw [dp,dq]
    exact (image_subset_iff_l e.map e.inj e.full).mpr sub

#print axioms issue30_pointed_common
#print axioms issue30_pointed_orders
end UltimateL.Intro.WeakCollapse
