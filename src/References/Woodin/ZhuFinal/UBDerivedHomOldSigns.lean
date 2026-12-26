import UBDerivedHomOldBirth
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
open UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.Sealing.Measure
variable {M W X:Structure.{0}} (ZM:M.Models ZF)(CW:W.Models ZFC)(ZX:X.Models ZF)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZM)
variable {w lam K P R:W.Domain} {f:X.Domain}
variable (j:FullMap W X)
local notation "G" => (fun p=>X.mem (j.map p) f)
local_alias "E" => extension_l W Z P R P (fun p=>X.mem (j.map p) f)
variable (e:FullMap W E)
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 8000000

include ZM CW ZX in
theorem vp_native_old_pair_stage_signs (a:FullMap M X)
    (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (high:Levy Z w lam K P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    {ω Rm A Ω Y F T S:M.Domain}(real:Baire_d J ω Rm)(dc:Dc_d J ω)
    (pair:GroundPair ZM ω Rm A Ω Y F T S)
    (bounded:∀x,X.mem x (a.map Rm)↔VpNativeBoundedReal Z j w lam f x)
    (s:Stage) {κ Y₀ F₀:W.Domain}
    (p₀:W.IsCartesianProduct I Y₀ w κ)(f₀:Fseq_space_d I w Y₀ F₀)
    {T₀ S₀:s.model.Domain}(tp:Tree_d (s.j.map F₀) T₀)(sp:Tree_d (s.j.map F₀) S₀)
    (we:r.map (s.i.map (s.j.map w))=a.map ω)
    (ye:r.map (s.i.map (s.j.map Y₀))=a.map Y)(fe:r.map (s.i.map (s.j.map F₀))=a.map F)
    (te:r.map (s.i.map T₀)=a.map T)(se:r.map (s.i.map S₀)=a.map S)
    (t:Stage)(_st:W.MemberSubset s.α t.α)(h:FullMap s.model t.model)(hn:SameStageNames s t h)
    {y:t.model.Domain}(fy:Fn0_d (t.j.map w) (t.j.map w) y):
    (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) (t.j.map w) (t.j.map w)
      (h.map (s.j.map Y₀)) (h.map (s.j.map F₀)) (h.map T₀) y ↔ X.mem (r.map (t.i.map y)) (a.map A))∧
    (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) (t.j.map w) (t.j.map w)
      (h.map (s.j.map Y₀)) (h.map (s.j.map F₀)) (h.map S₀) y ↔ ¬X.mem (r.map (t.i.map y)) (a.map A)):=by
  let ZE:=preserves_zf_l (Levy.poset Z high) Z gen
  let ZS:=ZFC.models_zf_l s.zfc
  let ZT:=ZFC.models_zf_l t.zfc
  let JT:=kp_pair_l (ZF.modelsKP ZT)
  have oldReal: X.mem (r.map (t.i.map y)) (a.map Rm):=(bounded _).mpr
    (vp_stage_real_is_bounded CW ZX j e hw ol high gen eg r rg t fy)
  obtain ⟨x,xR,xEq⟩:=(a.full Rm (r.map (t.i.map y))).mp oldReal
  have fx:Fn0_d ω ω x:=fn0_of_function_l (ZF.modelsKP ZM) ((real.2 x).mp xR)
  obtain ⟨q,qr⟩:=vp_full_compose ZX t.i r
  have xeq:q.map y=a.map x:=(qr y).trans xEq.symm
  have qw:q.map (t.j.map w)=a.map ω:=(qr _).trans
    ((congrArg r.map ((t.square w).trans (s.square w).symm)).trans we)
  have qY:q.map (h.map (s.j.map Y₀))=a.map Y:=(qr _).trans
    ((congrArg r.map ((congrArg t.i.map (hn.1 Y₀)).trans ((t.square Y₀).trans (s.square Y₀).symm))).trans ye)
  have qF:q.map (h.map (s.j.map F₀))=a.map F:=(qr _).trans
    ((congrArg r.map ((congrArg t.i.map (hn.1 F₀)).trans ((t.square F₀).trans (s.square F₀).symm))).trans fe)
  have qT:q.map (h.map T₀)=a.map T:=(qr _).trans
    ((congrArg r.map (maps_on_checked_subsets s t ZE h hn.1 tp.1)).trans te)
  have qS:q.map (h.map S₀)=a.map S:=(qr _).trans
    ((congrArg r.map (maps_on_checked_subsets s t ZE h hn.1 sp.1)).trans se)
  have wT:=image_omega_kp_l t.j.map t.j.inj t.j.full Z (ZF.modelsKP ZT) hw
  have wX:=image_omega_kp_l q.map q.inj q.full ZT (ZF.modelsKP ZX) wT
  have ωX:=image_omega_kp_l a.map a.inj a.full ZM (ZF.modelsKP ZX) real.1
  -- Read the two fixed checked word-space fields by the original image map.
  have pT':t.model.IsCartesianProduct JT (h.map (s.j.map Y₀)) (t.j.map w) (t.j.map κ):=
    (hn.1 Y₀).symm ▸ image_product_l (hEN:=ZT.1) (hPN:=KP.exists_pair (ZF.modelsKP ZT)) t.j.map t.j.inj t.j.full p₀
  have fT':Fseq_space_d JT (t.j.map w) (h.map (s.j.map Y₀)) (h.map (s.j.map F₀)):=
    (hn.1 Y₀).symm ▸ (hn.1 F₀).symm ▸ image_fseq_l Z ZT t.j.map t.j.inj t.j.full hw wT f₀
  have proj {B:s.model.Domain}{B':M.Domain}(tb:Tree_d (s.j.map F₀) B)(tb':Tree_d F B')
      (be:q.map (h.map B)=a.map B'):
      Tp_projection_d JT (t.j.map w) (t.j.map w) (h.map (s.j.map Y₀)) (h.map (s.j.map F₀)) (h.map B) y↔
      Tp_projection_d J ω ω Y F B' x:=by
    have ttree:=image_tree_l h.map h.inj h.full tb
    have pt:=Iff.intro (Tp_projection_d.image_l ZT ZX q.map q.inj q.full pT')
      (tp_projection_reflect_l ZT ZX q.map q.inj q.full wT wX (ZFC.dc_l JT t.zfc wT) pT' fT' ttree (fn0_function_l (ZF.modelsKP ZT) fy))
    have po:=Iff.intro (Tp_projection_d.image_l ZM ZX a.map a.inj a.full pair.2.1)
      (tp_projection_reflect_l ZM ZX a.map a.inj a.full real.1 ωX dc pair.2.1 pair.2.2.1 tb' (fn0_function_l (ZF.modelsKP ZM) fx))
    rw [qw,qY,qF,be,xeq] at pt
    exact pt.trans po.symm
  have signs:=pair.2.2.2.2.2 x fx
  have read:M.mem x A↔X.mem (r.map (t.i.map y)) (a.map A):=xEq ▸ a.mem.symm
  exact ⟨(proj tp pair.2.2.2.1 qT).trans (signs.1.trans read),
    (proj sp pair.2.2.2.2.1 qS).trans (signs.2.trans (not_congr read))⟩
#print axioms vp_native_old_pair_stage_signs
end UltimateL.HODSeat.RelativeDegree.Vopenka
