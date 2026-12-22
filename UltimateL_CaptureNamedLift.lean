import UltimateL_CaptureInternalDcl
import UltimateL_CaptureGeneric

/-!
# Lemmas 2.6, 2.8, and Corollary 2.9 on the internal side posets

Every output belongs to the coded carrier of all internal elementary
conditions. The model need not be externally well founded or ω-standard.
-/
namespace UltimateL.CaptureModel

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CoveringInternal
open UltimateL.CollapseTrace

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
    {a : Parameters M} {X Y W P R V Q S J : M.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

theorem exact_lift_internal (data : a.RankData I) (up : a.Upper I W P R)
    (xp : M.mem X P) (hy : a.LowCond I Y) (tr : Trace M X a.low J)
    (ey : EndExt M a.delta (V_d I) Y J) :
    ∃ H, M.mem H P ∧ EndExt M a.delta (V_d I) H X ∧ Trace M H a.low Y := by
  have hx : a.HighCond I X := up.sound Z xp
  have ba := data.low_sub Z
  have lb := (add_omega_limit I Z up.isOmega data.lamSuccSucc.1.1 data.lowSum).2
  have low : Agree M a.low a.relation (fun x y => Rd_entry_d x y W) :=
    fun x hx y hy => up.agrees x (ba _ hx) y (ba _ hy)
  have yy : Trace M Y a.low Y := fun x => ⟨fun h => ⟨h,hy.1.1 _ h⟩,And.left⟩
  have tb := v_transitive_l I data.lowRank
  have ta := v_transitive_l I data.highRank
  have pair := pairClosedTrace Z data.lowRank lb tb (Sub.refl _ _) hy.1 yy
  have ne := nonemptyTrace Z data.lowRank lb tb (Sub.refl _ _) hy.1 yy
  have wa := ta a.delta (hx.1.1 _ (hx.2.1 _ (by simp [Parameters.highNames]))) _ data.above
  obtain ⟨U,H,un,d,xh,_,hh⟩ := internal_graph_hull C up.isOmega wa data.above
    data.regular.isCardinal data.highRank up.limit up.coded up.well ((up.carrier X).mp xp)
    hy.2.2 (hy.1.1.trans ba) ne pair (named_high_windows C data hx)
  have eq := d.trace Z data.lowRank lb ta tb (Sub.refl _ _) ba (hx.1.agree up.agrees)
    (hy.1.agree low) (fun v xv vb => ey.1 v ((tr v).mpr ⟨xv,vb⟩))
    (named_low_windows C data hx) yy un
  exact ⟨H,(up.carrier H).mpr hh,(data.endExt_iff Z tr eq).mpr ⟨xh,ey⟩,eq⟩

/-- Exact projection of the internally coded orders. -/
theorem lemma_2_6_internal (data : a.RankData I)
    (up : a.Upper I W P R) (lo : a.Lower I V Q S) :
    ∃ π : M.Domain → M.Domain,
      (∀ X, Trace M X a.low (π X)) ∧
      (∀ X, M.mem X P → M.mem (π X) Q) ∧
      (∀ X Y, Entry_d M Y X R → Entry_d M (π Y) (π X) S) ∧
      (∀ X Y, M.mem X P → Entry_d M Y (π X) S →
        ∃ H, Entry_d M H X R ∧ π H = Y) := by
  obtain ⟨π,tr⟩ := Classical.axiomOfChoice
    (fun X => KP.intersection_exists_d (ZF.modelsKP Z) X a.low)
  refine ⟨π,tr,fun X xp => named_trace_mem Z data up lo xp (tr X),
    fun X Y h => named_trace_order Z data up lo h (tr Y) (tr X),?_⟩
  intro X Y xp y
  obtain ⟨yq,_,ey⟩ := (lo.graph Y (π X)).mp y
  obtain ⟨H,hp,eh,th⟩ := exact_lift_internal C data up xp (lo.sound Z yq) (tr X) ey
  exact ⟨H,(up.graph H X).mpr ⟨hp,xp,eh⟩,Trace.unique (tr H) th (ZFC.models_zf_l C).1⟩

/-- Capture a ground predense set by an internally elementary
end-extension of a given internal condition. -/
theorem lemma_2_8_internal (sc : Intro.SupercompactAt I a.delta)
    (data : a.Data I) (up : a.Upper I W P R) : NamedCaptureLift C a P := by
  intro E pred below X xp ex
  have hx : a.HighCond I X := up.sound Z xp
  obtain ⟨B,b,J,N,vb,db,pow,ba,ox,rx,tr,en,sn,ext,cap⟩ :=
    small_extension (C := C) sc data pred hx ex
  obtain ⟨U,tu⟩ := KP.intersection_exists_d (ZF.modelsKP Z) N a.towerRank
  have seed : Trace M N a.towerRank U := tu
  have vr := data.towerData.rank
  have rb : Sub M a.towerRank B := fun x h => (pow x).mpr (v_transitive_l I vr _ h)
  have orank := ZF.v_ordinal_mem_l I Z vr data.above
  have ne := (tu a.omega).mpr ⟨ext.1 _ ((tr a.omega).mpr ⟨ox,rb _ orank⟩),orank⟩
  have pair := localPairs Z vr data.regular.isLimitOrdinal rb en seed
  obtain ⟨D,Y,un,d,xh,_,hy⟩ := internal_graph_hull C up.isOmega (hx.1.1 _ ox) data.above
    data.regular.isCardinal data.highRank up.limit up.coded up.well ((up.carrier X).mp xp)
    (sn.mono Z seed.left) (seed.left.trans (Sub.trans en.1 ba)) ⟨a.omega,ne⟩ pair
    (named_high_windows C data.toRankData hx)
  have eq := d.trace_local Z vr data.regular.isLimitOrdinal (v_transitive_l I data.highRank)
    (v_transitive_l I vb) rb ba (hx.1.agree up.agrees) en ⟨a.omega,ne⟩
    (fun v xv vb => ext.1 _ ((tr v).mpr ⟨xv,vb⟩)) (successor_windows rx pow) seed un
  have db' : Sub M a.delta B := fun x dx =>
    ZF.v_ordinal_mem_l I Z vb ((v_ordinal_l I vb).transitive a.delta db x dx)
  refine ⟨Y,(up.carrier Y).mpr hy,⟨xh,?_⟩,capture_transfer (v_transitive_l I vr) below seed eq cap⟩
  intro x lowx xy
  have xr : M.mem x a.towerRank := by
    obtain ⟨β,_,hd,W,vw,xw⟩ := lowx
    exact v_transitive_l I vr W (ZF.v_mem_l I Z vw vr hd) x xw
  have xn := seed.left x ((eq x).mpr ⟨xy,xr⟩)
  exact tr.left x (ext.2 x (lowx.trace tr db') xn)

theorem corollary_2_9_internal (sc : Intro.SupercompactAt I a.delta)
    (data : a.Data I) (up : a.Upper I W P R) {K : M.Domain → Prop}
    (gen : Generic_d M P R P K) : CapturesAll a I (unionK M K) :=
  corollary_2_9_named C data.toRankData up gen (lemma_2_8_internal C sc data up)


universe v
theorem lemma_2_15_from_supercompact {N : Structure.{v}}
    (na : Nonempty {x // M.mem x a.thetaRank})
    {j : N.Domain → (rt_model_l a.thetaRank na).Domain}
    (pe : Pe_d (M := N) (N := rt_model_l a.thetaRank na) j)
    (n : N.Models ZFC) (vzf : (rt_model_l a.thetaRank na).Models ZF)
    (sc : Intro.SupercompactAt I a.delta) (data : a.Data I)
    (up : a.Upper I W P R) {K : M.Domain → Prop} (gen : Generic_d M P R P K)
    (range : ∀ x, (∃ t, j t = x) ↔ unionK M K x.val)
    {p δ : N.Domain} (jp : (j p).val = a.tower) (cut : (j δ).val = a.delta) :
    ∃ ω v r, (j ω).val = a.omega ∧ (j v).val = a.towerRank ∧
      Tower (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l n))) a.kind ω δ v p r ∧
      Generic_d N p r p (Induced N (rt_model_l a.thetaRank na) j p) :=
  lemma_2_15_named C na pe n vzf data.toRankData up gen
    (lemma_2_8_internal C sc data up) range jp cut

end UltimateL.CaptureModel
