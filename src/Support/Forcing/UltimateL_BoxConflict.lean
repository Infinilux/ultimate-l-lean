import UltimateL_ReflectedCut

/-!
# The two extensions and the fixed Π₂ matrix (§2.1, last contradiction)

The input names and their values are in the actual collapsed tower,
whereas the forcing premise uses the original low poset and a ground
parameter. The parameters are compared after passage into V[K].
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
    (preserves_zfc_l s.z.lower.order C s.z.hg) (preserves_zf_l (s.side.cond_order C) Zg s.gen)
    s.z.tower.omega above lim rank (sm.lower s.z.c rank) low lt high
    s.z.m s.z.injM s.z.fullM s.z.f s.z.injF s.z.fullF (s.z.fixesM s.z.κ)
    s.z.aligned φ ((same _).mpr tv) ((same _).mpr sv) ta sx
      (fun ν hv => bad ν ((same _).mp hv))
  exact s.contradiction data bound box matchArg ⟨y,t,hy,bad'⟩

/-- A witness to the matrix is itself named below the reflected cut. -/
theorem local_witness {φ : Matrix} (data : a.RankData Ig)
    (limit : D.IsLimitOrdinal a.lam)
    {V : D.Domain} (base : V_d Ig a.lam V) (small : CutSmall Ig a.lam V)
    (bound : ClosureAt C a κ) (box : MatrixDirectedBox C φ κ b)
    {τ σ : (Mc).Domain}
    (tv : D.mem (s.z.j τ).val V) (sv : D.mem (s.z.j σ).val V)
    {u x : (E).Domain}
    (ta : Qval_d Mc s.z.p s.z.r s.z.p G τ u)
    (sx : Qval_d Mc s.z.p s.z.r s.z.p G σ x)
    (matchArg : s.z.m u = s.z.e b) :
    ∃ ν : (Mc).Domain, D.mem (s.z.j ν).val V ∧
      ∃ y, Qval_d Mc s.z.p s.z.r s.z.p G ν y ∧ MatrixSat E φ u x y := by
  apply Classical.byContradiction
  exact fun h => s.names_conflict data limit base small bound box tv sv ta sx matchArg
    (fun ν hv y hy e => h ⟨ν,hv,y,hy,e⟩)


/-- In particular the collapsed initial condition cannot force that
this particular name is a counterexample. Membership in G is furnished
by the initial capture, not added as an extra premise. -/
theorem no_forced_local_failure {φ : Matrix} (data : a.RankData Ig)
    (limit : D.IsLimitOrdinal a.lam)
    {V : D.Domain} (base : V_d Ig a.lam V) (small : CutSmall Ig a.lam V)
    (bound : ClosureAt C a κ) (box : MatrixDirectedBox C φ κ b)
    {τ σ : (Mc).Domain}
    (tv : D.mem (s.z.j τ).val V) (sv : D.mem (s.z.j σ).val V)
    (ns : Name_d Mc s.z.p σ) {u : (E).Domain}
    (ta : Qval_d Mc s.z.p s.z.r s.z.p G τ u)
    (matchArg : s.z.m u = s.z.e b) :
    ¬ Forces_d Mc s.z.p s.z.r s.z.p (.neg (existsCode φ)) ((env Mc τ).push σ) s.b := by
  intro force
  obtain ⟨x,sx⟩ := name_value_l (R := s.z.r) (z := s.z.p) (U := G) ns
  have vals : ∀ i, Qval_d Mc s.z.p s.z.r s.z.p G
      (((env Mc τ).push σ).bound i) (((env E u).push x).bound i) :=
    Fin.cases sx (fun _ => ta)
  have lost := (forcing_closed_truth_l (ZFC.models_zf_l s.z.c) s.z.tower.order s.z.g
    (.neg (existsCode φ)) φ.code.closed ((env Mc τ).push σ) ((env E u).push x) vals).mp
      ⟨s.b,s.gb,force⟩
  obtain ⟨_,_,y,_,hy⟩ := s.local_witness data limit base small bound box tv sv ta sx matchArg
  exact lost ⟨y,hy⟩

end Start

theorem closure_full (full : a.kind = .full) : ClosureAt C a a.delta :=
  ⟨fun _ => rfl, fun h => by rw [full] at h; contradiction⟩

theorem closure_countable (count : a.kind = .countable)
    (succ : D.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ a.omega) :
    ClosureAt C a κ :=
  ⟨fun h => by rw [count] at h; contradiction, fun _ => succ⟩

end UltimateL.CoveringInternal
