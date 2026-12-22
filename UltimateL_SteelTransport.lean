import UltimateL_SteelComparison

/-! Old traces as a single indexed system. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality
universe u v t
variable {M : Structure.{u}} {D : Structure.{v}} {ι : Type t}

set_predicate GoodMeasure / goodMeasure_m (X T μ) in M :=
  ⟪FilterZF.maximal_sat_d(X,μ) ∧ ∀ F, fn0_sat_l(T,μ,F) →
    ∃ B ∈ μ, ∀ x Y, rd_entry0_sat_l(x,Y,F) → B ⊆ Y⟫

set_predicate Projection / projection_m (ν ρ p) in M :=
  ⟪∀ B ∈ ν, ∃ L ∈ ρ, ∀ x ∈ L, ∃ y ∈ B, rd_entry0_sat_l(x,y,p)⟫

variable (Z : M.Models ZF) (ZD : D.Models ZF) (e : FullMap M D)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ID" => kp_pair_l (ZF.modelsKP ZD)

include Z ZD in
theorem trace_list {w X : M.Domain} {μ : ι → M.Domain} {ν r : ι → D.Domain}
    (cover : Covers (M := D) (e.map w) r)
    (code : Coded (M := D) (e.map w) r ν)
    (tr : ∀ n, OldTrace e X (μ n) (ν n)) :
    (∃ S, ∀ n, M.mem (μ n) S) ∧ Coded (M := D) (e.map w) r (fun n => e.map (μ n)) := by
  obtain ⟨Y,F,ff,rows⟩ := code
  obtain ⟨S,pow⟩ := ZF.exists_powerSet Z X
  obtain ⟨T,pp⟩ := ZF.exists_powerSet Z S
  have bound n := (pp (μ n)).mpr (fun b hb => (pow b).mpr (((tr n b).mp hb).1))
  let R := e.map S
  let W := e.map w
  let U := e.map T
  have spec n b : D.mem b (e.map (μ n)) ↔ D.mem b R ∧
      ∃ A, Rd_entry_d (M := D) (r n) A F ∧ D.mem b A := by
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := (e.full _ _).mp h
      obtain ⟨sub,large⟩ := (tr n a).mp ha
      exact ⟨e.mem.mpr ((pow a).mpr sub),_,rows n,large⟩
    · rintro ⟨hb,A,hA,ba⟩
      obtain ⟨a,ha,rfl⟩ := (e.full S _).mp hb
      exact e.mem.mpr ((tr n a).mpr ⟨(pow a).mp ha,unique_edge ff hA (rows n) ▸ ba⟩)
  obtainₛ (point) H,fh,law := ⟪k ∈ W ↦ L ∈ U | ∀ b, b ∈ L ↔ b ∈ R ∧
    ∃ A, rd_entry0_sat_l(k,A,F) ∧ b ∈ A⟫ using ID
  case value =>
    intro k hk
    obtain ⟨n,rfl⟩ := cover k hk
    exact ⟨_,e.mem.mpr (bound n),spec n,
      fun A hA => ZD.1.eq_of_same_members _ _ (fun b => (spec n b).trans (hA b).symm)⟩
  exact ⟨⟨T,bound⟩,U,H,fn0_of_function_l (ZF.modelsKP ZD) fh,
    fun n => (law _ _).mpr ⟨(ff.bound_l (rows n)).1,spec n⟩⟩

include Z in
theorem trace_projects {X μ μ' p : M.Domain} {ν ν' : D.Domain}
    (tr : OldTrace e X μ ν) (tr' : OldTrace e X μ' ν')
    (ultra : FilterZF.Maximal_d (ℳ := D) (e.map X) ν')
    (fp : Fn0_d (M := M) X X p) (proj : Projects (M := D) ν ν' (e.map p)) :
    Projects (M := M) μ μ' p := by
  intro B hb
  obtain ⟨L,hl,hit⟩ := proj _ ((tr B).mp hb).2
  obtainₛ A,ha := ⟪x ∈ X | ∃ y ∈ B, rd_entry0_sat_l(x,y,p)⟫
  have ax : M.MemberSubset A X := fun x hx => ((ha x).mp hx).1
  refine ⟨A,(tr' A).mpr ⟨ax,ultra.1.2.2.1 L _ hl ?_ (mapped_sub e ax)⟩,
    fun x hx => ((ha x).mp hx).2⟩
  intro t ht
  obtain ⟨x,hx,rfl⟩ := (e.full X _).mp (ultra.1.1 L hl t ht)
  obtain ⟨y,hy,xy⟩ := hit _ ht
  obtain ⟨z,xz,rfl⟩ := read_edge e fp xy
  exact e.mem.mpr ((ha x).mpr ⟨hx,z,e.mem.mp hy,xz⟩)

variable (j : M.Domain → D.Domain) (el : Elementary j)
include Z ZD el

theorem push_good {X T μ : M.Domain} (u : FilterZF.Maximal_d (ℳ := M) X μ)
    (c : CompleteOn (M := M) T μ) :
    FilterZF.Maximal_d (ℳ := D) (j X) (j μ) ∧ CompleteOn (M := D) (j T) (j μ) := by
  let r : Env M 3 := ⟨fun n => [X,T,μ].get n,fun _ => X⟩
  exact (goodMeasure_sat_l ZD.1 (image_env_l j r) (.bound 0) (.bound 1) (.bound 2)).mp
    ((el _ (goodMeasure_m_freeClosed _ _ _ rfl rfl rfl) r).mp
      ((goodMeasure_sat_l Z.1 r (.bound 0) (.bound 1) (.bound 2)).mpr ⟨u,c⟩))

theorem push_proj {μ ρ p : M.Domain} (h : Projects (M := M) μ ρ p) :
    Projects (M := D) (j μ) (j ρ) (j p) := by
  let r : Env M 3 := ⟨fun n => [μ,ρ,p].get n,fun _ => μ⟩
  exact (projection_sat_l ZD.1 (image_env_l j r) (.bound 0) (.bound 1) (.bound 2)).mp
    ((el _ (projection_m_freeClosed _ _ _ rfl rfl rfl) r).mp
      ((projection_sat_l Z.1 r (.bound 0) (.bound 1) (.bound 2)).mpr h))

end UltimateL.Sealing.Measure
