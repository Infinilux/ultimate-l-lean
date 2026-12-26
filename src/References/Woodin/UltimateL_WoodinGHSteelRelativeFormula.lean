import UltimateL_WoodinGHSteelQueryAtoms
import UltimateL_WoodinGHSteelBairePrograms

/-! The fixed-forcing closure under *all* finite relative real formulas.
Each formula gets an actual cofinally complete ground presentation whose
literal checked tree reads the formula on every new real tuple. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary Pmax Relative
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
variable {w L P U : M.Domain} (c : SteelQueryContext C w L P U)
variable {G : M.Domain → Prop} (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l c.order Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E)
  (ground : ∀ z, Gval_d M P U P G z (e.map z))

def SteelReadRaw (Z₀ : M.Models ZF) {n} (w D : M.Domain)
    (p : (Fin n → M.Domain) → Prop) (r : M.Domain) : Prop :=
  ∃ v, Kq_raw_d (kp_pair_l (ZF.modelsKP Z₀)) w D v r ∧ p v

theorem steel_read_raw_of_pack {n} {w D : M.Domain} (Z₀ : M.Models ZF)
    (digits : Npair_d (kp_pair_l (ZF.modelsKP Z₀)) w D) {r : M.Domain}
    (p : (Fin n → M.Domain) → Prop) {v : Fin n → M.Domain}
    (pack : Kq_raw_d (kp_pair_l (ZF.modelsKP Z₀)) w D v r) :
    SteelReadRaw Z₀ w D p r ↔ p v := by
  constructor
  · rintro ⟨v',vr,h⟩
    exact steel_raw_unique Z₀ digits vr pack ▸ h
  · exact fun h => ⟨v,pack,h⟩

theorem steel_read_raw_false (Z₀ : M.Models ZF) {n} {w D r : M.Domain} :
    False ↔ SteelReadRaw Z₀ (n := n) w D (fun _ => False) r :=
  ⟨False.elim,fun ⟨_,_,h⟩ => h⟩

theorem steel_read_raw_not (Z₀ : M.Models ZF) {n} {w D r : M.Domain}
    (digits : Npair_d (kp_pair_l (ZF.modelsKP Z₀)) w D) (fr : Fn0_d w w r)
    (p : (Fin n → M.Domain) → Prop) :
    (¬ SteelReadRaw Z₀ w D p r) ↔ SteelReadRaw Z₀ w D (fun v => ¬p v) r := by
  obtain ⟨v,vr⟩ := kq_raw_decode_l Z₀ digits fr n
  exact (not_congr (steel_read_raw_of_pack Z₀ digits p vr)).trans
    (steel_read_raw_of_pack Z₀ digits (fun v => ¬p v) vr).symm

theorem steel_read_raw_and (Z₀ : M.Models ZF) {n} {w D r : M.Domain}
    (digits : Npair_d (kp_pair_l (ZF.modelsKP Z₀)) w D) (fr : Fn0_d w w r)
    (p q : (Fin n → M.Domain) → Prop) :
    (SteelReadRaw Z₀ w D p r ∧ SteelReadRaw Z₀ w D q r) ↔
      SteelReadRaw Z₀ w D (fun v => p v ∧ q v) r := by
  obtain ⟨v,vr⟩ := kq_raw_decode_l Z₀ digits fr n
  exact (and_congr (steel_read_raw_of_pack Z₀ digits p vr)
    (steel_read_raw_of_pack Z₀ digits q vr)).trans
      (steel_read_raw_of_pack Z₀ digits (fun v => p v ∧ q v) vr).symm

theorem steel_read_raw_exists (Z₀ : M.Models ZF) {n} {w D r : M.Domain}
    (digits : Npair_d (kp_pair_l (ZF.modelsKP Z₀)) w D) (fr : Fn0_d w w r)
    (p : (Fin (n+1) → M.Domain) → Prop) :
    (∃ y t, Fn0_d w w y ∧ Rp_d (kp_pair_l (ZF.modelsKP Z₀)) D r y t ∧ SteelReadRaw Z₀ w D p t) ↔
      SteelReadRaw Z₀ w D (fun v => ∃ y, Fn0_d w w y ∧ p (Fin.cases y v)) r := by
  let K₀ := ZF.modelsKP Z₀
  let I₀ := kp_pair_l K₀
  obtain ⟨v,vr⟩ := kq_raw_decode_l Z₀ digits fr n
  apply Iff.trans _ (steel_read_raw_of_pack Z₀ digits (fun v => ∃ y, Fn0_d w w y ∧ p (Fin.cases y v)) vr).symm
  constructor
  · rintro ⟨y,t,fy,pair,u,ur,up⟩
    have pr : Kq_raw_d I₀ w D (Fin.cases y v) t :=
      ⟨ur.real_l.1,fy,r,vr,pair⟩
    exact ⟨y,fy,(steel_raw_unique Z₀ digits ur pr) ▸ up⟩
  · rintro ⟨y,fy,up⟩
    obtain ⟨t,ft,pair⟩ := rp_exists_l I₀ Z₀ digits (fn0_function_l K₀ fr) (fn0_function_l K₀ fy)
    have pr : Kq_raw_d I₀ w D (Fin.cases y v) t := ⟨fn0_of_function_l K₀ ft,fy,r,vr,pair⟩
    exact ⟨y,t,fy,pair,Fin.cases y v,pr,up⟩

include c g e ground in
set_option maxHeartbeats 2500000 in
theorem steel_query_real_formula {A R : M.Domain} {B S : E.Domain}
    (real : Baire_d I w R) (real' : Baire_d J (e.map w) S)
    (oracle : SteelQuery C c g e (fun x => M.mem x A) (fun x => E.mem x B))
    {n} (φ : Rt_form_m n) :
    SteelQuery C c g e
      (SteelReadRaw Z w c.Dig (Rt_truth_d A R φ))
      (SteelReadRaw ZE (e.map w) (e.map c.Dig) (Rt_truth_d B S φ)) := by
  have di := kq_digits_image_l Z ZE e.map e.inj e.full c.digits
  have reals x : M.mem x R ↔ Fn0_d w w x :=
    (real.2 x).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  have reals' x : E.mem x S ↔ Fn0_d (e.map w) (e.map w) x :=
    (real'.2 x).trans ⟨fn0_of_function_l (ZF.modelsKP ZE),fn0_function_l (ZF.modelsKP ZE)⟩
  have bounded {d} (ψ : Formula 1 d) (hc : ψ.FreeClosed) (bd : ψ.IsDelta0) :
      SteelQuery C c g e
        (SteelReadRaw Z w c.Dig (Rt_truth_d A R (.bounded ψ hc bd)))
        (SteelReadRaw ZE (e.map w) (e.map c.Dig) (Rt_truth_d B S (.bounded ψ hc bd))) :=
    SteelQuery.congr C c g e (steel_query_bounded C c g e ground ψ hc bd)
      (fun _ _ => exists_congr fun _ => and_congr_right fun _ => Formula.closed_env_l ψ hc rfl)
      (fun _ _ => exists_congr fun _ => and_congr_right fun _ => Formula.closed_env_l ψ hc rfl)
  have notQ {d} {p : (Fin d → M.Domain) → Prop} {q : (Fin d → E.Domain) → Prop}
      (h : SteelQuery C c g e (SteelReadRaw Z w c.Dig p)
         (SteelReadRaw ZE (e.map w) (e.map c.Dig) q)) :=
    SteelQuery.congr C c g e (steel_query_not C c g e ground h)
      (fun _ fr => steel_read_raw_not Z c.digits fr p) (fun _ fr => steel_read_raw_not ZE di fr q)
  have existQ {d} {p : (Fin (d+1) → M.Domain) → Prop} {q : (Fin (d+1) → E.Domain) → Prop}
      (h : SteelQuery C c g e (SteelReadRaw Z w c.Dig p)
         (SteelReadRaw ZE (e.map w) (e.map c.Dig) q)) :
      SteelQuery C c g e
        (SteelReadRaw Z w c.Dig (fun v => ∃ y, M.mem y R ∧ p (Fin.cases y v)))
        (SteelReadRaw ZE (e.map w) (e.map c.Dig) (fun v => ∃ y, E.mem y S ∧ q (Fin.cases y v))) :=
    SteelQuery.congr C c g e (steel_query_exists C c g e h)
      (fun _ fr => (steel_read_raw_exists Z c.digits fr p).trans (exists_congr fun _ =>
        and_congr_right fun _ => exists_congr fun y => and_congr (reals y).symm Iff.rfl))
      (fun _ fr => (steel_read_raw_exists ZE di fr q).trans (exists_congr fun _ =>
        and_congr_right fun _ => exists_congr fun y => and_congr (reals' y).symm Iff.rfl))
  induction φ with
  | falsum =>
    exact SteelQuery.congr C c g e (steel_query_false C c g e)
      (fun _ _ => steel_read_raw_false Z) (fun _ _ => steel_read_raw_false ZE)
  | equal i j =>
    let ψ : Formula 1 _ := Formula.extensionalEq (.bound i) (.bound j)
    have hc : ψ.FreeClosed := rt_lower_closed_l (.equal i j) (.bound i) (.bound j) Term.bound rfl rfl (fun _ => rfl)
    have bd : ψ.IsDelta0 := .atom _ _ _
    exact SteelQuery.congr C c g e (bounded ψ hc bd)
      (fun _ _ => exists_congr fun _ => and_congr_right fun _ =>
        Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
      (fun _ _ => exists_congr fun _ => and_congr_right fun _ =>
        Formula.satisfies_extensionalEq_iff_eq ZE.1 ..)
  | member i j =>
    let ψ : Formula 1 _ := .mem (.bound i) (.bound j)
    have hc : ψ.FreeClosed := ⟨rfl,rfl⟩
    have bd : ψ.IsDelta0 := .mem _ _
    exact SteelQuery.congr C c g e (bounded ψ hc bd)
      (fun _ _ => exists_congr fun _ => and_congr_right fun _ => Formula.satisfies_mem_iff ..)
      (fun _ _ => exists_congr fun _ => and_congr_right fun _ => Formula.satisfies_mem_iff ..)
  | holds j => exact steel_query_slot C c g e oracle j
  | bounded ψ hc bd => exact bounded ψ hc bd
  | neg ψ ih => exact notQ ih
  | conj ψ χ ih jh =>
    exact SteelQuery.congr C c g e (steel_query_and C c g e ground ih jh)
      (fun _ fr => steel_read_raw_and Z c.digits fr _ _) (fun _ fr => steel_read_raw_and ZE di fr _ _)
  | existsR ψ ih => exact existQ ih
  | forallR ψ ih =>
    refine SteelQuery.congr C c g e (notQ (existQ (notQ ih))) (fun _ _ => ?_) (fun _ _ => ?_)
    · refine exists_congr fun v => and_congr_right fun _ => ?_
      exact ⟨fun h y yR => Classical.byContradiction (fun no => h ⟨y,yR,no⟩),
        fun h ⟨y,yR,no⟩ => no (h y yR)⟩
    · refine exists_congr fun v => and_congr_right fun _ => ?_
      exact ⟨fun h y yR => Classical.byContradiction (fun no => h ⟨y,yR,no⟩),
        fun h ⟨y,yR,no⟩ => no (h y yR)⟩

include c g e ground in
theorem steel_shared_formula_trees {A R : M.Domain} {B S : E.Domain}
    (real : Baire_d I w R) (real' : Baire_d J (e.map w) S)
    (oracle : SteelQuery C c g e (fun x => M.mem x A) (fun x => E.mem x B)) :
    HcSharedFormulaTrees Z ZE e w A R B S := by
  constructor
  intro n φ
  obtain ⟨κ,X,Q,F,T,U₀,_,_,row,lower,upper⟩ := steel_query_real_formula C c g e ground real real' oracle φ w c.wL
  refine ⟨X,Q,F,T,row.pair,row.words,row.tree,fun v vr => ?_⟩
  obtain ⟨r,pack⟩ := kq_raw_encode_l Z c.digits v (fun j =>
    fn0_of_function_l K ((real.2 _).mp (vr j)))
  have moved := steel_raw_image Z ZE e c.digits pack
  have digits := kq_digits_image_l Z ZE e.map e.inj e.full c.digits
  exact ⟨r,pack.real_l.1,
    ((lower _ pack.real_l.1).trans (steel_read_raw_of_pack Z c.digits _ pack)).symm,
    ((upper _ moved.real_l.1).trans (steel_read_raw_of_pack ZE digits _ moved)).symm⟩

include c g e ground in
theorem steel_hc_truth_of_named_native {A R : M.Domain} {B S : E.Domain}
    {Γ Q F T V : M.Domain}
    (real : Baire_d I w R) (real' : Baire_d J (e.map w) S)
    (sub : M.MemberSubset A R) (sub' : E.MemberSubset B S)
    (native : SteelMeasuredBelow (M:=M) w R L A)
    (name : SteelNamedPair C w P U Γ Q F T V)
    (old : ∀ x, Fn0_d w w x → (M.mem x A ↔ Tp_projection_d I w w Q F T x))
    (fresh : ∀ x, Fn0_d (e.map w) (e.map w) x →
      (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) x ↔ E.mem x B))
    (dc' : Dc_d J (e.map w)) {n} (φ : Kh_form_m n) (v : Fin n → M.Domain)
    (hc : ∀ j, Kh_counted_d w (v j)) :
    Kh_truth_d A (Kh_counted_d w) φ v ↔ Kh_truth_d B (Kh_counted_d (e.map w)) φ (e.map ∘ v) := by
  have query := steel_query_of_named_native C c g e ground real native name old
  have oracle := SteelQuery.congr C c g e query (fun _ _ => Iff.rfl) fresh
  have catalog := steel_shared_formula_trees C c g e ground real real' oracle
  exact hc_truth_of_shared_formula_trees Z ZE e c.omega (ZFC.dc_l I C c.omega)
    dc' real real' sub sub' catalog φ v hc


#print axioms steel_hc_truth_of_named_native
#print axioms steel_query_real_formula
#print axioms steel_shared_formula_trees
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
