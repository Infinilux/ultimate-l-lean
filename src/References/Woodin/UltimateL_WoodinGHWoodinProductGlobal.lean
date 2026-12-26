import UltimateL_WoodinGHWoodinProductCollapse
import UltimateL_RelativeTrace

/-! # The actual varying-HOD ultraproduct sits in the original universe

The value of an actual representative is defined internally by a bounded
Mostowski collapse. The definition does not fix a global rank bound.
Coherence and reflection identify precisely the quotient by the ultrafilter;
fullness uses representatives trimmed to the same transitive stage. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U F P w : M.Domain}

set_predicate NativeValue / nativeValue_m (I U F f x) in M :=
  ⟪∃ X A R z, Formula.satisfies_isTransitive_iff(X) ∧ (∀ t, t ∉ z) ∧ z ∈ X ∧
    StageFormula(I,U,F,X,A,R) ∧ f ∈ A ∧ Wc_value_d(A,R,f,x)⟫

include Z in
theorem native_value_exists (hw : M.IsOmega w) (dc : Dc_d J w) (u : Maximal_d (ℳ:=M) I U)
    (cc : Cc_d w I U) (f : Section I F) : ∃ x, NativeValue I U F f.graph x := by
  obtainₛ z, empty := ⟪∅[M]⟫
  obtainₛ t, pair := ⟪{f.bound,z}⟫
  obtain ⟨X,xt,tx,_⟩ := ZF.tc_exists_l J Z t
  have zx := xt _ tx z ((pair z).mpr (.inr rfl))
  have bx := xt _ tx f.bound ((pair _).mpr (.inl rfl))
  obtain ⟨A,R,s⟩ := stage_exists Z (F:=F) hw dc u cc X empty zx
  have fa := (s.family _).mpr ⟨extends_functions Z (xt _ bx) f.fn,f.hod⟩
  obtain ⟨y,fy⟩ := wc_value_exists_l K (ZF.separates_l Z) s.wf fa
  exact ⟨y,X,A,R,z,xt,empty,zx,stage_formula.mpr s,fa,fy⟩

include Z in
/-- Native values are equal exactly at equal germs, even if their two
certificates used unrelated bounds and two different collapse graphs. -/
theorem native_value_equal (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F)
    (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U) {f g x y : M.Domain}
    (v : NativeValue I U F f x) (q : NativeValue I U F g y) : x=y ↔ RawEq U f g := by
  obtain ⟨X,A,R,z,xt,empty,zx,ss,fa,px⟩ := v
  obtain ⟨Y,B,S,z',yt,empty',zy,tt,gb,py⟩ := q
  let s := stage_formula.mp ss
  let t := stage_formula.mp tt
  obtainₛ W,un := ⟪X ∪ Y⟫
  have XW : M.MemberSubset X W := fun i hi => (un i).mpr (.inl hi)
  have YW : M.MemberSubset Y W := fun i hi => (un i).mpr (.inr hi)
  have wt : M.TransitiveSet W := fun a aw b ba => ((un a).mp aw).elim
    (fun aX => XW b (xt a aX b ba)) (fun aY => YW b (yt a aY b ba))
  obtain ⟨C,T,r⟩ := stage_exists Z (F:=F) hw dc u cc W empty (XW z zx)
  have fc := stage_sub Z s r XW f fa
  have gc := stage_sub Z t r YW g gb
  obtain ⟨x',fx⟩ := wc_value_exists_l K (ZF.separates_l Z) r.wf fc
  obtain ⟨y',gy⟩ := wc_value_exists_l K (ZF.separates_l Z) r.wf gc
  have xx := value_coherent Z u.1 s r xt empty zx XW fa px fx
  have yy := value_coherent Z u.1 t r yt empty' zy YW gb py gy
  constructor
  · intro eq
    exact value_reflects Z params u r wt empty (XW z zx) fc gc fx ((yy.symm.trans (eq.symm.trans xx)) ▸ gy)
  · intro eq
    exact xx.trans ((value_congr Z u.1 r fc gc eq fx gy).trans yy.symm)

noncomputable def collapseValue (hw : M.IsOmega w) (dc : Dc_d J w) (u : Maximal_d (ℳ:=M) I U)
    (cc : Cc_d w I U) (f : Section I F) : M.Domain := (native_value_exists Z hw dc u cc f).choose

theorem collapseValue_spec (hw : M.IsOmega w) (dc : Dc_d J w) (u : Maximal_d (ℳ:=M) I U)
    (cc : Cc_d w I U) (f : Section I F) : NativeValue I U F f.graph (collapseValue Z hw dc u cc f) :=
  (native_value_exists Z hw dc u cc f).choose_spec

noncomputable def collapse (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F)
    (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U) (q : Germ u.1 F) : M.Domain :=
  Quotient.liftOn q (collapseValue Z hw dc u cc) (fun f g eq =>
    (native_value_equal Z hw dc params u cc
      (collapseValue_spec Z hw dc u cc f) (collapseValue_spec Z hw dc u cc g)).mpr ((raw_eq Z u.1 f g).mpr eq))

theorem collapse_spec (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F)
    (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U) (f : Section I F) :
    NativeValue I U F f.graph (collapse Z hw dc params u cc (germ u.1 f)) := collapseValue_spec Z hw dc u cc f

/-- Full transitive copy of H∞ native to the ambient model. Its range and
the image of every germ are defined in M by the single first-order
predicate NativeValue. There is no external well-foundedness assumption. -/
noncomputable def fullMap (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F)
    (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U) : FullMap (model Z u.1 F) M where
  map := collapse Z hw dc params u cc
  inj := by
    intro q t
    refine Quotient.inductionOn₂ q t (fun f g eq => ?_)
    exact Quotient.sound ((raw_eq Z u.1 f g).mp ((native_value_equal Z hw dc params u cc
      (collapse_spec Z hw dc params u cc f) (collapse_spec Z hw dc params u cc g)).mp eq))
  full := by
    intro q y
    refine Quotient.inductionOn q (fun f => ?_)
    obtain ⟨X,A,R,z,xt,empty,zx,ss,fa,fv⟩ := collapse_spec Z hw dc params u cc f
    let s := stage_formula.mp ss
    constructor
    · intro yv
      obtain ⟨g,ga,edge,gv⟩ := (wc_value_equation_l Z.1 (ZF.separates_l Z) s.wf fv y).mp yv
      let h := repSection s ga
      have v : NativeValue I U F h.graph y := ⟨X,A,R,z,xt,empty,zx,ss,ga,gv⟩
      refine ⟨germ u.1 h,(raw_mem Z u.1 h f).mp ((s.edges _ _).mp edge).2.2,?_⟩
      exact (native_value_equal Z hw dc params u cc (collapse_spec Z hw dc params u cc h) v).mpr
        ((raw_eq Z u.1 h h).mpr ⟨I,u.1.2.1,fun _ _ => rfl⟩)
    · rintro ⟨q,mem,eq⟩
      revert mem eq
      refine Quotient.inductionOn q (fun g mem eq => ?_)
      obtain ⟨t,ta,same,edge⟩ := stage_full Z u.1 s xt empty zx fa g
        ((raw_mem Z u.1 g (repSection s fa)).mp ((raw_mem Z u.1 g f).mpr mem))
      obtain ⟨v,vt⟩ := wc_value_exists_l K (ZF.separates_l Z) s.wf ta
      have tv : NativeValue I U F t v := ⟨X,A,R,z,xt,empty,zx,ss,ta,vt⟩
      have vy := (native_value_equal Z hw dc params u cc (collapse_spec Z hw dc params u cc g) tv).mpr same
      exact (wc_value_equation_l Z.1 (ZF.separates_l Z) s.wf fv y).mpr ⟨t,ta,edge,(vy.symm.trans eq) ▸ vt⟩

#print axioms native_value_equal
#print axioms fullMap
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
