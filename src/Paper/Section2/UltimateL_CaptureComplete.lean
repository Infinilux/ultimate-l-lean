import UltimateL_CaptureGraphHull

/-!
# Poveda 2.6 and 2.8 over arbitrary models of ZFC

The named conditions use external first-order elementarity, as in
Parameters.HighCond and Parameters.LowCond. No assumption of external
well-foundedness or standard natural numbers is used. In particular this
does *not* identify the external carrier with its internal code in
a nonstandard model.
-/
namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
    {k : Kind} {ω κ R b B E a₀ S X A θ W V Y J H δ : M.Domain}
    {names smaller : List M.Domain}

local notation "pairs(" C ")" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

variable {C : M.Models ZFC} {CN : N.Models ZFC}
local notation "I₀" => pairs(C)
local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)

theorem graph_projection_lift (hw : M.IsOmega ω) (high : Windows M X A A)
    (above : M.mem ω δ) (card : M.IsCardinal I₀ δ)
    (rank : V_d I₀ b B) (db : M.mem δ b) (ba : Sub M B A)
    (va : V_d I₀ θ A) (lim : M.IsLimitOrdinal θ) (lb : M.IsLimitOrdinal b)
    (rel : M.IsSetRelationOn I₀ V A) (wo : M.IsSetCodedWellOrder I₀ V A)
    (hx : XCond I₀ k ω δ rd(V) A names X)
    (hy : XCond I₀ k ω δ rd(V) B smaller Y)
    (tr : Trace M X B J) (ey : EndExt M δ (V_d I₀) Y J)
    (win : Windows M X B B) :
    ∃ H, XCond I₀ k ω δ rd(V) A names H ∧ EndExt M δ (V_d I₀) H X ∧ Trace M H B Y := by
  let Z := ZFC.models_zf_l C
  have yy : Trace M Y B Y := fun x => ⟨fun h => ⟨h, hy.1.1 x h⟩, And.left⟩
  have pair := pairClosedTrace Z rank lb (v_transitive_l _ rank) (Sub.refl _ _) hy.1 yy
  have ne := nonemptyTrace Z rank lb (v_transitive_l _ rank) (Sub.refl _ _) hy.1 yy
  obtain ⟨U,H,un,d,xh,_,hH⟩ := graph_hull C hw above card va lim rel wo hx
    hy.2.2 (hy.1.1.trans ba) ne pair high
  have eq := d.trace Z rank lb (v_transitive_l _ va) (v_transitive_l _ rank) (Sub.refl _ _)
    ba hx.1 hy.1
    (fun v xv vb => ey.1 v ((tr v).mpr ⟨xv, vb⟩)) win yy un
  have δB : Sub M δ B := fun x hx' => ZF.v_ordinal_mem_l I₀ Z rank
    ((v_ordinal_l I₀ rank).transitive _ db _ hx')
  refine ⟨H, hH, ey.of_restrict tr eq xh δB ?_, eq⟩
  rintro x ⟨β, _, hd, U, vu, hx'⟩
  exact v_transitive_l I₀ rank _ (ZF.v_mem_l I₀ Z vu rank
    ((v_ordinal_l I₀ rank).transitive _ db _ hd)) x hx'

theorem graph_capture_lift (hw : M.IsOmega ω) (high : Windows M X A A)
    (above : M.mem ω δ) (reg : M.IsRegularCardinal I₀ δ)
    (rank : V_d I₀ b B) (vr : V_d I₀ δ R) (db : M.mem δ b)
    (ba : Sub M B A) (below : Sub M E R)
    (va : V_d I₀ θ A) (lim : M.IsLimitOrdinal θ)
    (rel : M.IsSetRelationOn I₀ V A) (wo : M.IsSetCodedWellOrder I₀ V A)
    (hx : XCond I₀ k ω δ rd(V) A names X)
    (tr : Trace M X B J) (good : ∃ N, LocalClosure B N ∧ Small I₀ k ω δ N ∧
      EndExt M δ (V_d I₀) N J ∧ Ch_capture_d E N) (ox : M.mem ω X)
    (rx : M.mem R X) (pow : M.IsPowerSetOf B R) :
    ∃ Y, XCond I₀ k ω δ rd(V) A names Y ∧ EndExt M δ (V_d I₀) Y X ∧ Ch_capture_d E Y := by
  let Z := ZFC.models_zf_l C
  obtain ⟨N, en, sn, ext, cap⟩ := good
  obtain ⟨U, tu⟩ := KP.intersection_exists_d (ZF.modelsKP Z) N R
  have seed : Trace M N R U := tu
  have rb : Sub M R B := fun x h => (pow x).mpr (v_transitive_l I₀ vr _ h)
  have orank := ZF.v_ordinal_mem_l _ Z vr above
  have ne := (tu ω).mpr ⟨ext.1 _ ((tr ω).mpr ⟨ox,rb _ orank⟩),orank⟩
  have pair := localPairs Z vr reg.isLimitOrdinal rb en seed
  obtain ⟨D,Y,un,d,xh,_,hy⟩ := graph_hull C hw above reg.isCardinal va lim rel wo hx
    (sn.mono Z seed.left) (seed.left.trans (Sub.trans en.1 ba)) ⟨ω,ne⟩ pair high
  have eq := d.trace_local Z vr reg.isLimitOrdinal (v_transitive_l I₀ va) (v_transitive_l I₀ rank)
    rb ba hx.1 en ⟨ω,ne⟩ (fun v xv vb => ext.1 _ ((tr v).mpr ⟨xv, vb⟩))
    (successor_windows rx pow) seed un
  have db' : Sub M δ B := fun x dx =>
    ZF.v_ordinal_mem_l I₀ Z rank ((v_ordinal_l I₀ rank).transitive δ db x dx)
  refine ⟨Y, hy, ⟨xh, ?_⟩, capture_transfer (v_transitive_l I₀ vr) below seed eq cap⟩
  intro x lowx xy
  have xr : M.mem x R := by
    obtain ⟨β, _, hd, W, vw, xw⟩ := lowx
    exact v_transitive_l I₀ vr W (ZF.v_mem_l I₀ Z vw vr hd) x xw
  have xn := seed.left x ((eq x).mpr ⟨xy, xr⟩)
  exact tr.left x (ext.2 x (lowx.trace tr db') xn)


variable {a : Parameters M}
local notation "Z₀" => ZFC.models_zf_l C

theorem exact_lift_all (data : a.Data I₀)
    (hx : a.HighCond I₀ X) (hy : a.LowCond I₀ Y) (tr : Trace M X a.low J)
    (ey : EndExt M a.delta (V_d I₀) Y J) :
    ∃ H, a.HighCond I₀ H ∧ EndExt M a.delta (V_d I₀) H X ∧ Trace M H a.low Y := by
  obtain ⟨W,_,_,p⟩ := (Parameters.Data.posets C data).2
  have h := data.toRankData
  have ba := h.low_sub Z₀
  have lb := (add_omega_limit I₀ Z₀ p.isOmega h.lamSuccSucc.1.1 h.lowSum).2
  have agree := p.agrees
  have low : Agree M a.low a.relation (fun x y => Rd_entry_d x y W) :=
    fun x hx y hy => agree x (ba _ hx) y (ba _ hy)
  obtain ⟨H,hh,eh,th⟩ := graph_projection_lift (C := C) (names := a.highNames)
    (smaller := a.lowNames) p.isOmega (named_high_windows C h hx) h.above h.regular.isCardinal h.lowRank
    (h.delta_low Z₀) ba h.highRank p.limit lb p.coded p.well
    ⟨hx.1.agree agree,hx.2⟩ ⟨hy.1.agree low,hy.2⟩ tr ey (named_low_windows C h hx)
  exact ⟨H,⟨hh.1.agree (fun x hx y hy => (agree x hx y hy).symm),hh.2⟩,eh,th⟩

/-- Lemma 2.6: a total representative of the trace projection, the
carrier and order properties, and exact lifting of arbitrary stronger
low conditions. Neither a Skolem graph nor extra rank bounds are assumed. -/
theorem lemma_2_6_all (data : a.Data I₀) :
    ∃ π : M.Domain → M.Domain,
      (∀ X, Trace M X a.low (π X)) ∧
      (∀ X, a.HighCond I₀ X → a.LowCond I₀ (π X)) ∧
      (∀ X Y, EndExt M a.delta (V_d I₀) Y X → EndExt M a.delta (V_d I₀) (π Y) (π X)) ∧
      (∀ X Y, a.HighCond I₀ X → a.LowCond I₀ Y → EndExt M a.delta (V_d I₀) Y (π X) →
        ∃ H, a.HighCond I₀ H ∧ EndExt M a.delta (V_d I₀) H X ∧ π H = Y) := by
  obtain ⟨π,tr⟩ := Classical.axiomOfChoice
    (fun X => KP.intersection_exists_d (ZF.modelsKP Z₀) X a.low)
  refine ⟨π,tr,fun X hx => hx.project data.toRankData Z₀ (tr X),
    fun X Y h => h.restrict (tr X) (tr Y),?_⟩
  intro X Y hx hy ey
  obtain ⟨H,hh,eh,th⟩ := exact_lift_all (C := C) data hx hy (tr X) ey
  exact ⟨H,hh,eh,Trace.unique (tr H) th (ZFC.models_zf_l C).1⟩

open UltimateL.CoveringInternal

/-- Lemma 2.8. The only large cardinal assumption is the actual
internal supercompactness statement. -/
theorem lemma_2_8_all (sc : Intro.SupercompactAt I₀ a.delta) (data : a.Data I₀) :
    CaptureLift a I₀ := by
  intro E pred below X hx ex
  obtain ⟨B,b,J,U,vb,db,pow,ba,ox,rx,tj,cu,su,tu,cap⟩ :=
    small_extension (C := C) sc data pred hx ex
  obtain ⟨V,_,_,p⟩ := (Parameters.Data.posets C data).2
  have high := named_high_windows C data.toRankData hx
  obtain ⟨Y,hy,ext,caught⟩ := graph_capture_lift (C := C) (names := a.highNames)
    data.towerData.omega high data.above data.regular vb data.towerData.rank db ba below
    data.highRank p.limit p.coded p.well ⟨hx.1.agree p.agrees,hx.2⟩ tj
    ⟨U,cu,su,tu,cap⟩ ox rx pow
  exact ⟨Y,⟨hy.1.agree (fun x hx y hy => (p.agrees x hx y hy).symm),hy.2⟩,ext,caught⟩

end UltimateL.CaptureModel
