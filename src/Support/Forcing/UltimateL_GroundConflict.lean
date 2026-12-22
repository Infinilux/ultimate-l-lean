import UltimateL_BoxConflict
import UltimateL_PrelimTransfer
import UltimateL_PrelimInternalTransfer

/-!
# The ground forcing contradiction for both tower orders

Transport the relation on its carrier. A graph code outside that
carrier need not be fixed by the inverse collapse; using order
congruence avoids making any such assumption. The parameter name must
come from the elementary range, but the offending name need not.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel UltimateL.CollapseTrace
open UltimateL.Maximality UltimateL.Sealing UltimateL.Intro


universe u v
section
variable {M : Structure.{u}} {N : Structure.{v}}
    {j : M.Domain → N.Domain} {P R : M.Domain}

set_predicate TowerGraph_d / towerGraph_m (P R) in M :=
  ⟪∀ x y, entry_sat_l(x,y,R) ↔ x ∈ P ∧ y ∈ P ∧ ft_le_sat_l(x,y)⟫

theorem graph_up (me : Extensional M) (ne : Extensional N)
    (pe : Pe_d (M := M) (N := N) j) (ord : OrderGraph M P R) :
    OrderGraph N (j P) (j R) := by
  let ρ : Env M 2 := ⟨Fin.cases P (fun _ => R),fun _ => P⟩
  exact (towerGraph_sat_l ne (image_env_l j ρ) .newest (.bound 1)).mp
    ((pe _ (by simp -implicitDefEqProofs) ρ).mp
      ((towerGraph_sat_l me ρ .newest (.bound 1)).mpr ord))
end

variable {D : Structure.{u}} {a : Parameters D}
  {P R T κ b : D.Domain} {K : D.Domain → Prop}
  (C : D.Models ZFC)
namespace Start
variable {C : D.Models ZFC} (s : Start C a P R K)
local notation "Zg" => ZFC.models_zf_l C
local notation "Ig" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "F" => extension_l D (ZFC.models_zf_l C) s.z.Q s.z.S s.z.Q s.z.H
local notation "Mc" => rt_model_l s.z.B s.z.nb
local notation "Vθ" => rt_model_l a.thetaRank s.z.na
local notation "G" => Induced (rt_model_l s.z.B s.z.nb) (rt_model_l a.thetaRank s.z.na) s.z.j s.z.p
local notation "E" => extension_l (rt_model_l s.z.B s.z.nb) (ZFC.models_zf_l s.z.c)
  s.z.p s.z.r s.z.p
  (Induced (rt_model_l s.z.B s.z.nb) (rt_model_l a.thetaRank s.z.na) s.z.j s.z.p)



local notation "Zc" => ZFC.models_zf_l s.z.c

theorem target_zf (data : a.RankData Ig) : (Vθ).Models ZF :=
  ZFC.models_zf_l (models_of_elementary s.z.pe
    (rt_model_ext_l Zg.1 (v_transitive_l Ig data.middleRank) s.z.na) s.z.c)

theorem target_full (data : a.RankData Ig) (x : (Vθ).Domain) y :
    D.mem y x.val ↔ ∃ t : (Vθ).Domain, (Vθ).mem t x ∧ t.val = y :=
  ⟨fun h => ⟨⟨y,v_transitive_l Ig data.middleRank _ x.property _ h⟩,h,rfl⟩,
   fun ⟨_,h,eq⟩ => eq ▸ h⟩

theorem order_congr (data : a.RankData Ig) :
    ∀ x y, D.mem x a.tower → D.mem y a.tower →
      (Entry_d D x y a.towerOrder ↔ Entry_d D x y (s.z.j s.z.r).val) := by
  have n := s.target_zf data
  have g := graph_up Zc.1 n.1 s.z.pe (show OrderGraph Mc s.z.p s.z.r from s.z.tower.graph)
  intro x y hx hy
  obtain ⟨u,hu,rfl⟩ := (s.target_full data (s.z.j s.z.p) x).mp (s.z.jp.symm ▸ hx)
  obtain ⟨v,hv,rfl⟩ := (s.target_full data (s.z.j s.z.p) y).mp (s.z.jp.symm ▸ hy)
  have e := image_entry_iff_l Subtype.val (fun _ _ eq => Subtype.ext eq) (s.target_full data)
    (KP.exists_pair (ZF.modelsKP n)) Zg.1 u v (s.z.j s.z.r)
  rw [data.towerData.graph,← e,g]
  exact and_congr (iff_of_true hx hu) (and_congr (iff_of_true hy hv)
    (ft_le_native_l Zg (v_transitive_l Ig data.middleRank) s.z.na n u v).symm)


theorem name_iff (data : a.RankData Ig) (τ : (Mc).Domain) :
    Name_d Mc s.z.p τ ↔ Name_d D a.tower (s.z.j τ).val := by
  have n := s.target_zf data
  have inj : Function.Injective (Subtype.val : (Vθ).Domain → D.Domain) :=
    fun _ _ e => Subtype.ext e
  rw [← s.z.jp,elementary_name Zc n s.z.j s.z.pe]
  exact ⟨full_name n Zg Subtype.val inj (s.target_full data),
    internal_name n Zg Subtype.val inj (s.target_full data)
      (rank_subsetLift data.middleRank s.z.na)⟩

/-- The failure supplied by the original forcing theorem is now
enough: this is an assertion about the actual ground forcing relation
at p, not an extra hypothesis about the collapsed model's truth. -/
theorem no_rejection {φ : Matrix} (data : a.RankData Ig)
    (limit : D.IsLimitOrdinal a.lam)
    {V : D.Domain} (base : V_d Ig a.lam V) (small : CutSmall Ig a.lam V)
    (bound : ClosureAt C a κ) (box : MatrixDirectedBox C φ κ b)
    {τ : (Mc).Domain} (tv : D.mem (s.z.j τ).val V)
    {w : D.Domain} (wv : D.mem w V) (hw : Name_d D a.tower w)
    {u : (E).Domain} (ta : Qval_d Mc s.z.p s.z.r s.z.p G τ u)
    (matchArg : s.z.m u = s.z.e b) :
    ¬ Rejects D a.tower a.towerOrder a.tower a.p φ (s.z.j τ).val w := by
  intro f
  have n := s.target_zf data
  have inj : Function.Injective (Subtype.val : (Vθ).Domain → D.Domain) :=
    fun _ _ e => Subtype.ext e
  have nt := (s.name_iff data τ).mp (qval_name_l ta)
  have args : ∀ t : Term 2, Name_d D a.tower (t.eval (argumentPair D (s.z.j τ).val w)) :=
    name_push (ρ := ⟨fun _ => (s.z.j τ).val,fun _ => (s.z.j τ).val⟩)
      (fun t => by cases t <;> exact nt) hw
  have bp : D.mem a.p a.tower := by
    rw [←s.hb,←s.z.jp]
    exact (mem_iff s.z.pe _ _).mp s.gb.1
  have f' : Rejects D a.tower (s.z.j s.z.r).val a.tower a.p φ (s.z.j τ).val w :=
    (forces_order_l (s.order_congr data) Zg (reject φ) _ args a.p bp).mp f
  obtain ⟨L,eq,_,_⟩ := s.cut_model data base small
  have order := image_cond_order_l (ZF.modelsKP n) Zg.1 Subtype.val inj (s.target_full data)
    (elementary_order Zc n s.z.j s.z.pe s.z.tower.order)
  rw [←s.z.jp,←s.hb] at f'
  rw [←s.z.jp] at hw
  rw [←eq] at wv
  obtain ⟨σ,sv,x,sx,bad⟩ := internal_negative_witness Zc n Zg s.z.j s.z.pe Subtype.val inj
    (s.target_full data) (rank_subsetLift data.middleRank s.z.na)
    s.z.tower.order order s.z.g s.gb φ ta (V := L) wv hw f'
  rw [eq] at sv
  exact s.names_conflict data limit base small bound box tv sv ta sx matchArg
    (fun _ _ y _ => bad y)

#print axioms name_iff
#print axioms no_rejection

end Start

end UltimateL.CoveringInternal
