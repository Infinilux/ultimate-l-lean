import UBDerivedHCCounted
import ColumnRelativeGeneric
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE
set_option maxHeartbeats 2000000

include Z ZE in
theorem vp_cond_order_pull (e : FullMap M E) {B L z : M.Domain}
    (O : Cond_order_d E (e.map B) (e.map L) (e.map z)) :
    Cond_order_d M B L z := by
  have ent p q := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 p q L
  exact ⟨fun p pb=>(ent p p).mpr (O.refl _ (e.mem.mpr pb)),
    fun p q r pb qb rb pq qr=>(ent p r).mpr
      (O.trans _ _ _ (e.mem.mpr pb) (e.mem.mpr qb) (e.mem.mpr rb) ((ent p q).mp pq) ((ent q r).mp qr)),
    fun p pb pz=>e.inj (O.zero _ (e.mem.mpr pb) ((ent p z).mp pz))⟩

include Z ZE in
theorem vp_dense_below_pull (e : FullMap M E) {P L z D p : M.Domain}
    (d : Dense_d E (e.map P) (e.map L) (e.map z) (fun q=>E.mem q (e.map D)) (e.map p)) :
    Dense_d M P L z (fun q=>M.mem q D) p := by
  intro r rb
  have ent a b := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 a b L
  obtain ⟨q,qr,qd⟩ := d (e.map r) ⟨e.mem.mpr rb.1,fun h=>rb.2.1 (e.inj h),(ent r p).mp rb.2.2⟩
  obtain ⟨q₀,qP,rfl⟩ := (e.full P q).mp qr.1
  exact ⟨q₀,⟨qP,fun h=>qr.2.1 (congrArg e.map h),(ent q₀ r).mpr qr.2.2⟩,e.mem.mp qd⟩

include Z ZE in
theorem vp_gset_image (e : FullMap M E) {P L z D H : M.Domain}
    (g : Gset_d P L z D H) :
    Gset_d (e.map P) (e.map L) (e.map z) (e.map D) (e.map H) := by
  have f : VpFilter P L z H := ⟨fun p ph=>(g.proper p ph).1,
    fun h=>(g.proper z h).2 rfl,g.inhabited,fun p ph q qc pq=>g.upward p q ph qc pq,fun p ph q qh=>g.directed p q ph qh⟩
  have f' := vp_filter_image Z ZE e f
  refine ⟨fun p ph=>⟨f'.1 p ph,fun eq=>f'.2.1 (eq ▸ ph)⟩,
    f'.2.2.1,fun p q ph qc pq=>f'.2.2.2.1 p ph q qc pq,fun p q ph qh=>f'.2.2.2.2 p ph q qh,?_⟩
  intro p ph A ad den
  obtain ⟨p₀,p₀h,rfl⟩ := (e.full H p).mp ph
  obtain ⟨A₀,A₀d,rfl⟩ := (e.full D A).mp ad
  obtain ⟨q,qh,qa⟩ := g.meets p₀ p₀h A₀ A₀d (vp_dense_below_pull Z ZE e den)
  exact ⟨e.map q,e.mem.mpr qh,e.mem.mpr qa⟩

variable {W : Structure.{0}} (ZW : W.Models ZF)
local_alias "KW" => ZF.modelsKP ZW

include Z ZE ZW in
/-- Realize a small forcing generic in the original AD model even
when the target ground W itself lives only in the Prikry extension.
It suffices that W's actual complete dense family and order are HC
in that extension. The genuine no-new-HC theorem descends them,
and original DC constructs the generic. -/
theorem vp_ground_generic_hc_family (e : FullMap M E) (j : FullMap W E)
    {w R : M.Domain} (real : Baire_d J w R) (dc : Dc_d J w)
    (real' : Baire_d I (e.map w) (e.map R))
    {P L p D : W.Domain}
    (order : Cond_order_d W P L P) (hp : W.mem p P)
    (family : ∀ A,W.mem A D↔Dense_set_d W P L P A)
    (hcD : HCActual (M:=E) (e.map w) (j.map D))
    (hcL : HCActual (M:=E) (e.map w) (j.map L)) :
    ∃ H,E.MemberSubset (e.map H) (j.map P)∧E.mem (j.map p) (e.map H) ∧
      Generic_d W P L P (fun q=>E.mem (j.map q) (e.map H)) := by
  have pd : W.mem P D := (family P).mpr
    ⟨fun q hq=>⟨hq,fun eq=>KP.mem_irrefl_d KW P (eq ▸ hq)⟩,
      fun q hq ne=>⟨q,below_refl_l order hq ne,hq⟩⟩
  obtain ⟨D₀,Dhc,ed⟩ := vp_no_new_hc_counted Z ZE e real real' hcD
  obtain ⟨P₀,Pd,ep⟩ := (e.full D₀ (j.map P)).mp (ed.symm ▸ j.mem.mpr pd)
  obtain ⟨p₀,pp,eb⟩ := (e.full P₀ (j.map p)).mp (ep.symm ▸ j.mem.mpr hp)
  obtain ⟨L₀,el⟩ := vp_no_new_hc Z ZE e real real' hcL
  have dcD := vp_hc_actual_countable Z (w:=w) Dhc
  obtain ⟨f,ff,fe⟩ := countable_nonempty_enum Z dcD ⟨P₀,Pd⟩
  have oe := image_cond_order_l KW ZE.1 j.map j.inj j.full order
  have ord : Cond_order_d M P₀ L₀ P₀ := vp_cond_order_pull Z ZE e (ep.symm ▸ el.symm ▸ oe)
  have dense A (ad : M.mem A D₀) : Dense_set_d M P₀ L₀ P₀ A := by
    obtain ⟨A',aD,ea⟩ := (j.full D (e.map A)).mp (ed ▸ e.mem.mpr ad)
    have d := image_global_dense_l ZW ZE.1 j.map j.inj j.full ((family A').mp aD)
    exact vp_global_dense_pull Z ZE e (ep.symm ▸ el.symm ▸ ea ▸ d)
  obtain ⟨H,ph,g⟩ := countable_filter_l Z ord real.1 dc dense ff fe pp
  have g' := vp_gset_image Z ZE e g
  have g'' : Gset_d (j.map P) (j.map L) (j.map P) (j.map D) (e.map H) :=
    ep ▸ el ▸ ed ▸ g'
  exact ⟨H,fun q qh=>(g''.proper q qh).1,eb ▸ e.mem.mpr ph,
    g''.ground_global_l ZW ZE.1 j.map j.inj j.full order (fun A ad=>(family A).mpr ad)⟩

#print axioms vp_cond_order_pull
#print axioms vp_gset_image
#print axioms vp_ground_generic_hc_family
end UltimateL.HODSeat.RelativeDegree.Vopenka
