import UltimateL_NamedDescent
import UltimateL_GroundConflict
import UltimateL_PrelimInternalTransfer

/-!
# The low-box contradiction for internally defined side forcings

Use the subset-lift property of V_Θ when pulling forcing and names
back along its inclusion. This needs neither external well-foundedness
nor standardness of the ground model's natural numbers.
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

universe u
variable {D : Structure.{u}} {a : Parameters D}
  {P R T κ b : D.Domain} {K : D.Domain → Prop}
  (C : D.Models ZFC)
namespace NamedStart
variable {C : D.Models ZFC} (s : NamedStart C a P R K)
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
local notation "Jc" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.z.c))

/-- The common cutoff in Υ is the *internal* second successor. -/
theorem successors (A : a.RankData Ig) :
    ∃ ν, (s.z.j ν).val = a.lamPlus ∧
      (Mc).IsCardinalSuccessor Jc ν s.lam ∧ (Mc).IsCardinalSuccessor Jc s.z.κ ν := by
  obtain ⟨X,kx⟩ := s.gen.inhabited
  have hx : a.HighCond Ig X := s.side.sound Zg (s.gen.proper X kx).1
  have lt : D.mem a.lamPlus a.thetaRank := v_transitive_l Ig A.middleRank _
    (s.z.κval ▸ (s.z.j s.z.κ).property) _ A.lamSuccSucc.2.1
  obtain ⟨ν,eq⟩ := (s.z.range ⟨a.lamPlus,lt⟩).mpr ⟨X,kx,(hx.successors Zg A).1⟩
  have jν : (s.z.j ν).val = a.lamPlus := congrArg Subtype.val eq
  refine ⟨ν,jν,?_,?_⟩
  · apply collapse_cardinal_successor Zg s.z.na s.z.pe Zc A.middleRank
      A.thetaRegular.isLimitOrdinal
    rw [jν,s.jlam]; exact A.lamSucc
  · apply collapse_cardinal_successor Zg s.z.na s.z.pe Zc A.middleRank
      A.thetaRegular.isLimitOrdinal
    rw [s.z.κval,jν]; exact A.lamSuccSucc

theorem cut_model (data : a.RankData Ig) {V : D.Domain}
    (base : V_d Ig a.lam V) (small : CutSmall Ig a.lam V) :
    ∃ L, (s.z.j L).val = V ∧ V_d Jc s.lam L ∧ CutSmall Jc s.lam L := by
  have tr := v_transitive_l Ig data.middleRank
  have n : (Vθ).Models ZFC :=
    models_of_elementary s.z.pe (rt_model_ext_l Zg.1 tr s.z.na) s.z.c
  have wz := preserves_zf_l s.side.order Zg s.gen
  obtain ⟨L,eq,vl⟩ := collapse_rank_of_height Zg s.z.nb s.z.na s.z.pe wz
    s.z.h.collapse.transitive data.thetaRegular.isLimitOrdinal data.middleRank s.lam
    (s.jlam.symm ▸ base)
  refine ⟨L,eq,(hierarchy_as_rank wz s.z.h.collapse.transitive s.z.nb (ZF.modelsKP Zc)
    s.lam L).mp vl,?_⟩
  apply collapse_cut C s.z.na n s.z.pe Zc data.middleRank data.thetaRegular.isLimitOrdinal
  · rw [eq,s.jlam]; exact base
  · rw [eq,s.jlam]; exact small

theorem cut_ordinals (data : a.RankData Ig) (limit : D.IsLimitOrdinal a.lam) :
    (Mc).mem s.z.ω s.lam ∧ (Mc).mem s.z.δ s.lam ∧
      (Mc).IsLimitOrdinal s.lam ∧ (Mc).mem s.lam s.z.κ ∧ (Mc).IsLimitOrdinal s.z.κ := by
  have ld : (Mc).mem s.z.δ s.lam := (mem_iff s.z.pe _ _).mpr
    (show D.mem (s.z.j s.z.δ).val (s.z.j s.lam).val from by
      rw [s.z.cut,s.jlam];exact data.deltaLam)
  have base := (limit_transfer s.z.pe s.lam).mpr
    ((rt_limit_l (v_transitive_l Ig data.middleRank) s.z.na (ZF.modelsKP Zg) _).mpr
      (s.jlam.symm ▸ limit))
  have above : (Mc).mem s.z.ω s.lam := base.1.transitive _ ld _
    ((mem_iff s.z.pe _ _).mpr (show D.mem (s.z.j s.z.ω).val (s.z.j s.z.δ).val from by
      rw [s.z.jw,s.z.cut];exact data.above))
  obtain ⟨ν,_,s₁,s₂⟩ := s.successors data
  have lt := s₂.1.1.transitive _ s₂.2.1 _ s₁.2.1
  have high := s₂.1.1.transitive _ lt _ above
  exact ⟨above,ld,base,lt,ZF.infiniteCardinal_isLimitOrdinal Zc Jc s.z.tower.omega
    (ZF.omega_cardinal_l Jc Zc s.z.tower.omega)
    ⟨s₂.1,ZF.exists_inclusionInjection Zc Jc (s₂.1.1.transitive _ high)⟩⟩

theorem positive {φ : Matrix} (A : a.RankData Ig) (bound : ClosureAt C a κ)
    (box : MatrixDirectedBox C φ κ b) {y : (F).Domain} (matchArg : s.z.f y = s.z.e b) :
    Maximality.Sat F φ y := by
  obtain ⟨t,val⟩ := gval_exists_l Zg s.z.hg b
  have eq := s.z.injF (matchArg.trans (s.z.fixesF b t val).symm)
  exact eq.symm ▸ box_in_extension C s.z.lower.order s.z.hg
    (lower_directed C A s.z.lower bound) box val

/-- A transferred failure at one particular counterexample contradicts
the conclusion of the forcing theorem in the projected extension. -/
theorem contradiction {φ : Matrix} (A : a.RankData Ig) (bound : ClosureAt C a κ)
    (box : MatrixDirectedBox C φ κ b) {u : (E).Domain} (matchArg : s.z.m u = s.z.e b)
    (failure : ∃ y x, s.z.f y = s.z.m u ∧ ∀ t, ¬ MatrixSat F φ y x t) : False := by
  obtain ⟨y,x,hy,bad⟩ := failure
  obtain ⟨t,hit⟩ := (sat_iff F φ y).mp (s.positive A bound box (hy.trans matchArg)) x
  exact bad t hit

/-- Failure at one pair of names below the cut would transfer to the
projected extension, contrary to the box. No reflected cardinality
estimate, projected genericity or Π₂ correctness is assumed here. -/
theorem names_conflict {φ : Matrix} (data : a.RankData Ig)
    (limit : D.IsLimitOrdinal a.lam)
    {V : D.Domain} (base : V_d Ig a.lam V) (small : CutSmall Ig a.lam V)
    (bound : ClosureAt C a κ) (box : MatrixDirectedBox C φ κ b)
    {τ σ : (Mc).Domain}
    (tv : D.mem (s.z.j τ).val V) (sv : D.mem (s.z.j σ).val V)
    {u x : (E).Domain}
    (ta : Qval_d Mc s.z.p s.z.r s.z.p G τ u)
    (sx : Qval_d Mc s.z.p s.z.r s.z.p G σ x)
    (matchArg : s.z.m u = s.z.e b)
    (bad : ∀ ν : (Mc).Domain, D.mem (s.z.j ν).val V →
      ∀ y, Qval_d Mc s.z.p s.z.r s.z.p G ν y → ¬ MatrixSat E φ u x y) :
    False := by
  obtain ⟨L,eq,rank,sm⟩ := s.cut_model data base small
  obtain ⟨above,ld,lim,lt,high⟩ := s.cut_ordinals data limit
  have same (ν : (Mc).Domain) : (Mc).mem ν L ↔ D.mem (s.z.j ν).val V :=
    (mem_iff s.z.pe ν L).trans
      (show D.mem (s.z.j ν).val (s.z.j L).val ↔ _ from by rw [eq])
  have low := s.z.tower.in_window (ZFC.models_zf_l s.z.c) ld rank
  obtain ⟨y,t,hy,_,bad'⟩ := Prelim.names_failure s.z.c s.z.tower.order s.z.g
    (preserves_zfc_l s.z.lower.order C s.z.hg) (preserves_zf_l s.side.order Zg s.gen)
    s.z.tower.omega above lim rank (sm.lower s.z.c rank) low lt high
    s.z.m s.z.injM s.z.fullM s.z.f s.z.injF s.z.fullF (s.z.fixesM s.z.κ)
    s.z.aligned φ ((same _).mpr tv) ((same _).mpr sv) ta sx
      (fun ν hv => bad ν ((same _).mp hv))
  exact s.contradiction data bound box matchArg ⟨y,t,hy,bad'⟩

theorem name_iff (data : a.RankData Ig) (τ : (Mc).Domain) :
    Name_d Mc s.z.p τ ↔ Name_d D a.tower (s.z.j τ).val := by
  have n := s.target_zf data
  have inj : Function.Injective (Subtype.val : (Vθ).Domain → D.Domain) :=
    fun _ _ e => Subtype.ext e
  rw [← s.z.jp,elementary_name Zc n s.z.j s.z.pe]
  exact ⟨full_name n Zg Subtype.val inj (s.target_full data),
    internal_name n Zg Subtype.val inj (s.target_full data) (rank_subsetLift data.middleRank s.z.na)⟩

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
    (s.target_full data) (rank_subsetLift data.middleRank s.z.na) s.z.tower.order order s.z.g s.gb φ ta (V := L) wv hw f'
  rw [eq] at sv
  exact s.names_conflict data limit base small bound box tv sv ta sx matchArg
    (fun _ _ y _ => bad y)

end NamedStart
end UltimateL.CoveringInternal
