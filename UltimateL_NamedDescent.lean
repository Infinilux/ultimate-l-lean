import UltimateL_NamedStart
import UltimateL_SeedDescentReflection
import UltimateL_GraphDescent

/-! # Descending classes in any named local presentation

The contradiction is internal to V[K]. It uses the actual inverse
collapse graph as a parameter for separating the class of images,
not external well-foundedness of V or VΘ. -/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Sealing
open UltimateL.Prelim UltimateL.CollapseTrace UltimateL.Intro UltimateL.Seed

universe u
variable {D : Structure.{u}}
namespace NamedStart

variable {a : Parameters D} {P R : D.Domain} {K : D.Domain → Prop}
  {C : D.Models ZFC} (s : NamedStart C a P R K)
local notation "Zg" => ZFC.models_zf_l C
local notation "Ig" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "Zc" => ZFC.models_zf_l s.z.c
local notation "Mc" => rt_model_l s.z.B s.z.nb
local notation "Vθ" => rt_model_l a.thetaRank s.z.na
local notation "G" => Induced (rt_model_l s.z.B s.z.nb) (rt_model_l a.thetaRank s.z.na) s.z.j s.z.p
local notation "E" => extension_l (rt_model_l s.z.B s.z.nb) (ZFC.models_zf_l s.z.c)
  s.z.p s.z.r s.z.p
  (Induced (rt_model_l s.z.B s.z.nb) (rt_model_l a.thetaRank s.z.na) s.z.j s.z.p)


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



theorem read_descent (data : a.RankData Ig)
    {b X T : (Mc).Domain} {t : Fin 4 → (Mc).Domain}
    (forced : ForcedDescent D a.tower a.towerOrder a.p (s.z.j b).val
      (s.z.j X).val (s.z.j T).val (fun i => (s.z.j (t i)).val)) :
    ForcedDescent Mc s.z.p s.z.r s.b b X T t := by
  have n := s.target_zf data
  have inj : Function.Injective (Subtype.val : (Vθ).Domain → D.Domain) :=
    fun _ _ e => Subtype.ext e
  have order := image_cond_order_l (ZF.modelsKP n) Zg.1 Subtype.val inj (s.target_full data)
    (elementary_order Zc n s.z.j s.z.pe s.z.tower.order)
  have bp : D.mem a.p a.tower := by
    rw [←s.hb,←s.z.jp]
    exact (mem_iff s.z.pe _ _).mp s.gb.1
  have forced' : ForcedDescent D a.tower (s.z.j s.z.r).val a.p (s.z.j b).val
      (s.z.j X).val (s.z.j T).val (fun i => (s.z.j (t i)).val) :=
    ⟨forced.base,(s.order_congr data _ _ bp forced.base).mp forced.below,
      forced.names,forced.rank,forced.generic,forced.table,
      (forces_order_l (s.order_congr data) Zg descentCode _ (descent_names forced.names)
        _ bp).mp forced.force⟩
  rw [←s.z.jp,←s.hb] at forced'
  exact collapse_descent Zc n Zg s.z.j s.z.pe Subtype.val inj (s.target_full data)
    (rank_subsetLift data.middleRank s.z.na) s.z.tower.order order
    s.gb.1 (s.z.g.proper _ s.gb).2 forced'

theorem descent_absurd (data : a.RankData Ig)
    {b X T : (Mc).Domain} {t : Fin 4 → (Mc).Domain}
    {Y Q : D.Domain}
    (table : Fe_table_d false (s.z.j X).val a.tower (s.z.j X).val Y Q (s.z.j T).val)
    (forced : ForcedDescent D a.tower a.towerOrder a.p (s.z.j b).val
      (s.z.j X).val (s.z.j T).val (fun i => (s.z.j (t i)).val)) : False := by
  obtain ⟨e,checks,full,inj⟩ := check_map_l s.z.tower.order Zc s.z.g s.gb
  have ground (x) : Gval_d Mc s.z.p s.z.r s.z.p G x (e x) :=
    (gval_check_map_l s.z.tower.order Zc s.z.g s.gb e checks x _).mpr rfl
  obtain ⟨H,S,hH,bad⟩ := (s.read_descent data forced).read Zc s.z.tower.order s.z.g e ground s.gb
  have zn := s.target_zf data
  have ze := preserves_zf_l s.z.tower.order Zc s.z.g
  rw [←s.z.jp] at table
  have selects := pull_selected Zg (v_transitive_l Ig data.middleRank) s.z.na zn s.z.pe Zc
    (X:=X) (T:=T) s.z.g table ze.1 inj full hH

  have zw := preserves_zf_l s.side.order Zg s.gen
  let ι : (Vθ).Domain → (extension_l D Zg P R P K).Domain := fun x => s.z.e x.val
  have ii : Function.Injective ι := fun _ _ he => Subtype.ext (s.z.h.inj he)
  have fi := image_full_comp_l (M:=Vθ) Subtype.val s.z.e (s.target_full data) s.z.h.full
  have graph (x y) : Rd_entry_d (s.z.m (e x)) y s.z.σ ↔ y = ι (s.z.j x) := by
    rw [s.z.fixesM x _ (ground x)]
    exact ⟨fun h => s.z.h.collapse.inverse_eq h (s.z.graph x),fun h => h.symm ▸ s.z.graph x⟩
  exact graph_no_descent s.z.tower.graph ze inj full zw s.z.fullM fi s.z.pe (ZF.modelsKP zn)
    s.z.c s.z.tower.omega s.z.tower.rank s.z.tower.carrier.refines s.z.g ii s.z.injM
    hH selects graph bad

end NamedStart
end UltimateL.CoveringInternal
