import UltimateL_SeedDescentNames
import UltimateL_ChartArbitrary

/-!
# Well-foundedness of every bounded quotient of either tower

Reflect only a hypothetical bad part of a single set-sized quotient,
and a name for that part. In the local extension each of its graphs
gives a genuine representative. Applying the forward factor yields a
nonempty subclass without a minimal member of the well-founded VΘ.
Neither a full embedding of the original quotient nor surjectivity of
the local factor is assumed here.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Sealing
open UltimateL.Prelim UltimateL.CollapseTrace UltimateL.Intro UltimateL.Seed

universe u
variable {D : Structure.{u}}
namespace Start

variable {a : Parameters D} {P R : D.Domain} {K : D.Domain → Prop}
  {C : D.Models ZFC} (s : Start C a P R K)
local notation "Zg" => ZFC.models_zf_l C
local notation "Ig" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "Zc" => ZFC.models_zf_l s.z.c
local notation "Mc" => rt_model_l s.z.B s.z.nb
local notation "Vθ" => rt_model_l a.thetaRank s.z.na
local notation "G" => Induced (rt_model_l s.z.B s.z.nb) (rt_model_l a.thetaRank s.z.na) s.z.j s.z.p
local notation "E" => extension_l (rt_model_l s.z.B s.z.nb) (ZFC.models_zf_l s.z.c)
  s.z.p s.z.r s.z.p
  (Induced (rt_model_l s.z.B s.z.nb) (rt_model_l a.thetaRank s.z.na) s.z.j s.z.p)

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

theorem descent_absurd (wf : WellFounded D.mem) (data : a.RankData Ig)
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
  have pe : Pe_d (M:=ft_structure_l Zc s.z.tower.graph s.z.g) (N:=Vθ)
      (Seed.factor s.z.pe (ZF.modelsKP zn) Zc s.z.tower.graph s.z.g) :=
    Seed.elementary s.z.pe (ZF.modelsKP zn) s.z.c s.z.tower.omega
      s.z.tower.rank s.z.tower.carrier.refines s.z.tower.graph s.z.g
  have wfθ : WellFounded (Vθ).mem := InvImage.wf Subtype.val wf
  exact no_descent Zc s.z.tower.graph s.z.g ze inj full hH selects pe wfθ bad

end Start

variable (C : D.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {k : Kind} {ω δ V P R p X Y Q T b : D.Domain} {v : Fin 4 → D.Domain}

theorem countable_no_descent
    (wf : WellFounded D.mem) (enum : Nat → D.Domain) (onto : Function.Surjective enum)
    (high : UnboundedInaccessibles C) (sc : SupercompactAt I δ)
    (tower : Tower I k ω δ V P R) (hp : D.mem p P)
    (table : Fe_table_d false X P X Y Q T)
    (forced : ForcedDescent D P R p b X T v) : False := by
  let ps : Fin 7 → D.Domain := Fin.cases b (Fin.cases X (Fin.cases T v))
  obtain ⟨μ,B,base,lim,dm,_,ki,fi,_,tv⟩ := parameter_cut C tower.omega tower.limit.1 δ X p ps
  obtain ⟨θ,lt,reg,strong⟩ := high μ lim.1
  obtain ⟨a,spec,_,_,_,_,_,J',O,real,K,s,h,eq⟩ := parameter_at_cuts C wf enum onto sc tower
    hp dm base ki fi ps tv lt reg strong
  let t := fun i : Fin 4 => h i.succ.succ.succ
  have eb : (s.z.j (h 0)).val = b := eq 0
  have ex : (s.z.j (h 1)).val = X := eq 1
  have et : (s.z.j (h 2)).val = T := eq 2
  have ev : (fun i => (s.z.j (t i)).val) = v := funext fun i => eq i.succ.succ.succ
  apply s.descent_absurd wf real.toRankData (X:=h 1) (T:=h 2) (b:=h 0) (t:=t) (Y:=Y) (Q:=Q)
  · rw [spec.tower,ex,et]
    exact table
  · rw [spec.tower,spec.order,spec.condition,eb,ex,et,ev]
    exact forced

theorem no_forced_descent
    (wf : WellFounded D.mem) (high : UnboundedInaccessibles C) (sc : SupercompactAt I δ)
    (tower : Tower I k ω δ V P R) (hp : D.mem p P)
    (table : Fe_table_d false X P X Y Q T)
    (forced : ForcedDescent D P R p b X T v) : False := by
  let ps : Fin 15 → D.Domain := Fin.cases ω (Fin.cases δ (Fin.cases V (Fin.cases P
    (Fin.cases R (Fin.cases p (Fin.cases X (Fin.cases Y
      (Fin.cases Q (Fin.cases T (Fin.cases b v))))))))))
  obtain ⟨M,CM,wfM,⟨enum,onto⟩,j,pe,h,eq⟩ := wf_hull C wf 15 ps
  let t := fun i : Fin 4 => h i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  have et : (fun i => j (t i)) = v := funext fun i =>
    eq i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  have e0 : j (h 0) = ω := eq 0
  have e1 : j (h 1) = δ := eq 1
  have e2 : j (h 2) = V := eq 2
  have e3 : j (h 3) = P := eq 3
  have e4 : j (h 4) = R := eq 4
  have e5 : j (h 5) = p := eq 5
  have e6 : j (h 6) = X := eq 6
  have e7 : j (h 7) = Y := eq 7
  have e8 : j (h 8) = Q := eq 8
  have e9 : j (h 9) = T := eq 9
  have e10 : j (h 10) = b := eq 10
  rw [←e1] at sc
  rw [←e0,←e1,←e2,←e3,←e4] at tower
  rw [←e5,←e3] at hp
  rw [←e6,←e3,←e7,←e8,←e9] at table
  rw [←e3,←e4,←e5,←e10,←e6,←e9,←et] at forced
  have ZM := ZFC.models_zf_l CM
  exact countable_no_descent CM wfM enum onto (reflect_high C CM j pe high)
    (reflect_sc C CM j pe sc) (reflect_tower C CM j pe tower hp)
    ((mem_iff pe _ _).mpr hp) (elementary_table ZM Z j pe table)
    (elementary_descent ZM Z j pe forced)

variable {J : D.Domain → Prop} (tower : Tower I k ω δ V P R)
  (gen : Generic_d D P R P J)
local_alias "EJ" => extension_l D Z P R P J
include tower gen in
theorem bounded_quotient_wf
    (wf : WellFounded D.mem) (high : UnboundedInaccessibles C)
    (sc : SupercompactAt I δ)
    {e : D.Domain → EJ.Domain} (inj : Function.Injective e)
    (full : ∀ x y, EJ.mem y (e x) ↔ ∃ z, D.mem z x ∧ e z = y)
    (ground : ∀ x, Gval_d D P R P J x (e x))
    {A q B L : EJ.Domain} (quot : Fe_quotient_d Z (G:=J) e X A q B L) :
    Wf_rel_d B L := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨H,hH,_⟩ := gen.value_set_l Z tower.order e ground
  obtain ⟨_,_,T,table⟩ := fe_table_exists_l Z false X P X
  obtain ⟨S,desc⟩ := descent_of_failure Z gen (preserves_zf_l tower.order Z gen)
    inj full hH table quot bad
  obtain ⟨p,t,hp,forced⟩ := force_descent Z tower.order gen e ground hH hb desc
  exact no_forced_descent C wf high sc tower (gen.proper p hp).1 table forced

end UltimateL.CoveringInternal
