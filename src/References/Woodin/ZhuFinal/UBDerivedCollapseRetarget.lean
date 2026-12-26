import UBDerivedActualDensePush
import YesMetaZFC.Model.Forcing.Collapse.ProductFixedTail
import YesMetaZFC.Model.Forcing.Ground.OrderCongruence
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W E : Structure.{0}} (CW : W.Models ZFC) (ZE : E.Models ZF)
local_alias "ZW" => ZFC.models_zf_l CW
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
set_option maxHeartbeats 3000000

/-- Only accepted conditions' order relations matter. -/
theorem vp_generic_order_congr {B R S z : W.Domain} {G : W.Domain→Prop}
    (g : Generic_d W B R z G)
    (rel : ∀ p q,W.mem p B→W.mem q B→(Entry_d W p q R↔Entry_d W p q S)) :
    Generic_d W B S z G := by
  refine ⟨g.proper,g.inhabited,?_,?_,?_⟩
  · intro p q pg qb pq
    exact g.upward p q pg qb ((rel p q (g.proper p pg).1 qb).mpr pq)
  · intro p q pg qg
    obtain ⟨r,rg,rp,rq⟩ := g.directed p q pg qg
    exact ⟨r,rg,(rel r p (g.proper r rg).1 (g.proper p pg).1).mp rp,
      (rel r q (g.proper r rg).1 (g.proper q qg).1).mp rq⟩
  · intro p pg D den
    exact g.meets p pg D (fun q qb=>by
      obtain ⟨r,rb,rd⟩ := den q ⟨qb.1,qb.2.1,(rel q p qb.1 (g.proper p pg).1).mp qb.2.2⟩
      exact ⟨r,⟨rb.1,rb.2.1,(rel r q rb.1 qb.1).mpr rb.2.2⟩,rd⟩)

include CW ZE in
/-- Retarget a genuine ordinal collapse generic to any actual
small collapsing poset with top, preserving the full ambient
extension image. In particular the target can be the finite
tail block of a Levy-product prefix. -/
theorem vp_actual_collapse_retarget (j : FullMap W E)
    {ω κ P L Q T a : W.Domain} {G : W.Domain→Prop}
    (hw : W.IsOmega ω) (big : W.IsUncountableCardinal J ω κ)
    (space : Fseq_space_d J ω κ P)
    (LO : Cond_order_d W P L P)
    (order : ∀ p q,Entry_d W p q L↔W.mem p P∧W.mem q P∧W.MemberSubset q p)
    (gen : Generic_d W P L P G)
    (r : FullMap (extension_l W ZW P L P G) E)
    (ground : ∀ a y,Gval_d W P L P G a y→r.map y=j.map a)
    (O : Cond_order_d W Q T Q) (ha : W.mem a Q)
    (top : ∀ q,W.mem q Q→Entry_d W q a T)
    (sz : W.CardinalLessOrEqual J Q κ)
    (coll : Collapses_d Q T Q a ω κ) :
    ∃ H,E.MemberSubset H (j.map Q)∧
      ∃ (_ : Generic_d W Q T Q (fun q=>E.mem (j.map q) H)),
        ∃ h : FullMap (extension_l W ZW Q T Q (fun q=>E.mem (j.map q) H)) E,
          (∀ a y,Gval_d W Q T Q (fun q=>E.mem (j.map q) H) a y→h.map y=j.map a)∧
          ∀ x : (extension_l W ZW P L P G).Domain,∃ y,h.map y=r.map x := by
  -- Keep the existing public parameter for compatibility.
  have _ := LO
  have nz : a≠Q := fun eq=>KP.mem_irrefl_d KW Q (eq ▸ ha)
  obtain ⟨b,T₀,w,f,hb,ab,hT,hw',name⟩ := coll.name_l CW O ha nz
  obtain ⟨C,F,S,Γ,cone,ordC,fs,so,ordF,map⟩ := kripke_map_l CW O hw big sz name hb ab hT hw'
  have CQ : C=Q := ZW.1.eq_of_same_members C Q fun p=>(cone p).trans
    ⟨And.left,fun qp=>⟨qp,fun eq=>KP.mem_irrefl_d KW Q (eq ▸ qp),top p qp⟩⟩
  subst C
  have FP : F=P := ZW.1.eq_of_same_members F P fun p=>(fs p).trans (space p).symm
  subst F
  have rel p q (_ : W.mem p P) (_ : W.mem q P) : Entry_d W p q S ↔ Entry_d W p q L := (so p q).trans (order p q).symm
  have gs := vp_generic_order_congr gen (fun p q hp hq=>(rel p q hp hq).symm)
  obtain ⟨k,km,ki,ks,kg⟩ := extension_order_congr_l ZW rel (G:=G)
  let B₀ := extension_l W ZW P S P G
  let B₁ := extension_l W ZW P L P G
  have kfull (a : B₀.Domain) (y : B₁.Domain) : B₁.mem y (k a) ↔ ∃ b,B₀.mem b a∧k b=y := by
    obtain ⟨b,rfl⟩ := ks y
    exact (km b a).symm.trans ⟨fun h=>⟨b,h,rfl⟩,fun ⟨c,h,eq⟩=>ki eq ▸ h⟩
  let s : FullMap B₀ E := ⟨r.map ∘ k,r.inj.comp ki,by
    intro a y
    constructor
    · intro h
      obtain ⟨v,va,rfl⟩ := (r.full (k a) y).mp h
      obtain ⟨b,ba,rfl⟩ := (kfull a v).mp va
      exact ⟨b,ba,rfl⟩
    · rintro ⟨b,ba,rfl⟩
      exact r.mem.mpr ((km b a).mp ba)⟩
  have sg a y (h : Gval_d W P S P G a y) : s.map y=j.map a := ground a (k y) ((kg a y).mp h)
  obtain ⟨H,sub,read,generic,h,hg,same⟩ :=
    vp_actual_dense_push ZW ZE j ordF O map ha top gs s sg
  exact ⟨H,sub,generic,h,hg,fun x=>by
    obtain ⟨b,bx⟩ := ks x
    obtain ⟨y,eq⟩ := same b
    exact ⟨y,eq.trans (congrArg r.map bx)⟩⟩

#print axioms vp_actual_collapse_retarget
end UltimateL.HODSeat.RelativeDegree.Vopenka
