import UBDerivedLevyPrefixFactor
import YesMetaZFC.Model.Forcing.Ground.FiniteSetImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap M N)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
set_option maxHeartbeats 6500000
include Z W in
/-- Every actual finite subset of one checked carrier has an old
finite-subset preimage, including internal nonstandard finite size. -/
theorem zhu_finite_subset_pull {w A : M.Domain}{B : N.Domain}
    (hw : M.IsOmega w) (hw' : N.IsOmega (e.map w))
    (fin : Finite_d J (e.map w) B) (sub : N.MemberSubset B (e.map A)) :
    ∃ a,M.MemberSubset a A∧e.map a=B := by
  obtain ⟨n,hn,h⟩ := fin
  obtain ⟨m,g,hm,_,bij⟩ := ZF.small_enumeration_l J W (ZF.omega_cardinal_l J W hw') hn h
  have gA : N.IsSetFunctionFromTo J g m (e.map A) :=
    ⟨bij.1.1.1,bij.1.1.2.1,fun i hi=>by obtain ⟨b,bB,ib⟩:=bij.1.1.2.2 i hi;exact ⟨b,sub _ bB,ib⟩⟩
  obtain ⟨k,f,kw,fn,mk,gf⟩ := image_finite_function_pull_l Z W e.map e.inj e.full hw hw' hm gA
  subst m g
  obtain ⟨a,ar⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have aa : M.MemberSubset a A := fun x xa=>by
    obtain ⟨i,ix⟩ := (ar x).mp xa
    exact fn.output_mem_of_pairMember ix
  have eq : e.map a=B := W.1.eq_of_same_members _ _ fun b=>by
    constructor
    · intro hb
      obtain ⟨x,xa,rfl⟩ := (e.full a b).mp hb
      obtain ⟨i,ix⟩ := (ar x).mp xa
      exact bij.1.1.output_mem_of_pairMember ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1 i x f).mp ix)
    · intro hb
      obtain ⟨i,im,ib⟩ := bij.2 b hb
      obtain ⟨i0,iw,rfl⟩ := (e.full k i).mp im
      obtain ⟨x,xA,rfl⟩ := (e.full A b).mp (sub _ hb)
      have ix := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1 i0 x f).mpr ib
      exact e.mem.mpr ((ar x).mpr ⟨i0,ix⟩)
  exact ⟨a,aa,eq⟩

include Z W in
/-- All genuine checked Levy-slice conditions are preserved and
exhaust the new slice, using actual finite ground pullback. -/
theorem zhu_levy_slice_image {w lam K D P R : M.Domain}
    (hw : M.IsOmega w) (hw' : N.IsOmega (e.map w))
    (s : ZhuLevySlice Z w lam K D P R) :
    ZhuLevySlice W (e.map w) (e.map lam) (e.map K) (e.map D) (e.map P) (e.map R) := by
  let ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1
  let pos := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) e.map e.inj e.full s.positions
  let mem {a b : M.Domain} : N.mem (e.map a) (e.map b)↔M.mem a b := e.mem
  have read {p : M.Domain} :
      Fn_d I w K lam p∧LevyValues w D p↔Fn_d J (e.map w) (e.map K) (e.map lam) (e.map p)∧LevyValues (e.map w) (e.map D) (e.map p) := by
    refine and_congr (and_congr ?_ (image_finite_set_iff_l Z W e.map e.inj e.full hw hw')) ?_
    · refine ⟨image_pfn_l (hN:=W.1) (pairN:=KP.exists_pair (ZF.modelsKP W)) e.map e.inj e.full,?_⟩
      intro h
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro a ap
        obtain ⟨x,y,kp⟩ := h.1.1 (e.map a) (e.mem.mpr ap)
        obtain ⟨u,v,pair,_,_⟩ := image_kpair_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full kp
        exact ⟨u,v,pair⟩
      · intro x y z xy xz
        exact e.inj (h.1.2 _ _ _ ((ent x y p).mp xy) ((ent x z p).mp xz))
      · intro x y xy
        have h1:=h.2 _ _ ((ent x y p).mp xy)
        exact ⟨e.mem.mp h1.1,e.mem.mp h1.2⟩
    · constructor
      · rintro lv x y ⟨b,kp,bp⟩
        obtain ⟨a,ap,rfl⟩ := (e.full p b).mp bp
        obtain ⟨x0,y0,pp,xx,yy⟩ := image_kpair_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full kp
        obtain ⟨ξ,ξd,n,nw,kp,yξ⟩ := lv x0 y0 ⟨a,pp,ap⟩
        exact ⟨e.map ξ,e.mem.mpr ξd,e.map n,e.mem.mpr nw,xx ▸ image_kpair_l e.map e.full kp,yy ▸ e.mem.mpr yξ⟩
      · intro lv x y xy
        obtain ⟨ξ,ξd,n,nw,kp,yξ⟩ := lv (e.map x) (e.map y) ((ent x y p).mp xy)
        obtain ⟨u,ud,rfl⟩ := (e.full D ξ).mp ξd
        obtain ⟨v,vw,rfl⟩ := (e.full w n).mp nw
        exact ⟨u,ud,v,vw,(image_kpair_iff_l (ZF.modelsKP Z) W.1 e.map e.inj e.full).mpr kp,e.mem.mp yξ⟩
  refine ⟨pos,?_,?_⟩
  · intro p
    constructor
    · intro pp
      obtain ⟨p0,pP,rfl⟩ := (e.full P p).mp pp
      exact read.mp ((s.conditions p0).mp pP)
    · rintro ⟨fn,lv⟩
      obtain ⟨V,prod⟩ := ZF.exists_cartesianProduct Z I K lam
      have ip := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) e.map e.inj e.full prod
      have sub : N.MemberSubset p (e.map V) := by
        intro a ap
        obtain ⟨x,y,xy⟩ := fn.1.1.1 a ap
        have ab := fn.1.2 x y ⟨a,xy,ap⟩
        exact (ip a).mpr ⟨x,ab.1,y,ab.2,xy⟩
      obtain ⟨a,av,eq⟩ := zhu_finite_subset_pull Z W e hw hw' fn.2 sub
      exact eq ▸ e.mem.mpr ((s.conditions a).mpr (read.mpr (eq.symm ▸ ⟨fn,lv⟩)))
  · intro p q
    constructor
    · rintro ⟨b,kp,bR⟩
      obtain ⟨a,ar,rfl⟩ := (e.full R b).mp bR
      obtain ⟨u,v,uv,eu,ev⟩ := image_kpair_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full kp
      have h := (s.order u v).mp ⟨a,uv,ar⟩
      exact ⟨eu ▸ e.mem.mpr h.1,ev ▸ e.mem.mpr h.2.1,eu ▸ ev ▸ (image_subset_iff_l e.map e.inj e.full).mpr h.2.2⟩
    · rintro ⟨pP,qP,sub⟩
      obtain ⟨u,up,rfl⟩ := (e.full P p).mp pP
      obtain ⟨v,vp,rfl⟩ := (e.full P q).mp qP
      exact (ent u v R).mp ((s.order u v).mpr ⟨up,vp,(image_subset_iff_l e.map e.inj e.full).mp sub⟩)

#print axioms zhu_finite_subset_pull
#print axioms zhu_levy_slice_image
end UltimateL.RouteCol
