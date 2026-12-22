import UltimateL_SteelMeasure

/-! Restriction of a highly complete ultrafilter to the ground model.
The classifying table is built from an actual name. Its rows are subsets
of the forcing, so the completeness requirement does not depend on the
cardinality of the space on which the ultrafilter lives. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality
universe u v
variable {M : Structure.{u}} {D : Structure.{v}}

theorem mapped_sub (e : FullMap M D) {X Y : M.Domain} (h : M.MemberSubset X Y) :
    D.MemberSubset (e.map X) (e.map Y) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (e.full X z).mp hz
  exact e.mem.mpr (h x hx)

theorem mapped_edge (e : FullMap M D) {x y F : M.Domain} (h : Rd_entry_d (M := M) x y F) :
    Rd_entry_d (M := D) (e.map x) (e.map y) (e.map F) := by
  obtain ⟨p,k,hp⟩ := h
  exact ⟨e.map p,image_kpair_l e.map e.full k,e.mem.mpr hp⟩

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
/-- One point reads all answers to a small list of ultrafilter queries. -/
theorem simultaneous {X ν T S F : M.Domain}
    (ultra : FilterZF.Maximal_d (ℳ := M) X ν)
    (complete : CompleteOn (M := M) T ν) (fn : Fn0_d (M := M) T S F)
    (sub : ∀ B, M.mem B S → M.MemberSubset B X) :
    ∃ x, M.mem x X ∧ ∀ i B, Rd_entry_d (M := M) i B F → (M.mem x B ↔ M.mem B ν) := by
  have select (B : M.Domain) (hB : M.mem B S) :
      ∃ A, M.mem A ν ∧ ∀ x, M.mem x A ↔ M.mem x X ∧ (M.mem x B ↔ M.mem B ν) := by
    by_cases pos : M.mem B ν
    · exact ⟨B,pos,fun x => ⟨fun h => ⟨sub B hB x h,iff_of_true h pos⟩,fun h => h.2.mpr pos⟩⟩
    obtain ⟨P,pow⟩ := ZF.exists_powerSet Z X
    obtain ⟨A,diff⟩ := KP.difference_exists_d (ZF.modelsKP Z) B X
    have ha := (FilterZF.maximal_decides_d (ZF.modelsKP Z) pow ultra (sub B hB) diff).resolve_left pos
    exact ⟨A,ha,fun x => by simp only [diff x,pos,iff_false]⟩
  have hf := fn0_function_l (ZF.modelsKP Z) fn
  obtainₛ (point) G,fg,law := ⟪i ∈ T ↦ A ∈ ν | ∃ B, rd_entry0_sat_l(i,B,F) ∧
    ∀ x, x ∈ A ↔ x ∈ X ∧ (x ∈ B ↔ B ∈ ν)⟫ using I
  case value =>
    intro i hi
    obtain ⟨B,hB,ib⟩ := hf.2.2 i hi
    obtain ⟨A,ha,read⟩ := select B hB
    refine ⟨A,ha,⟨B,ib,read⟩,?_⟩
    rintro C ⟨E,ie,hC⟩
    have eq := hf.1.2 i B E ib ie
    subst E
    exact Z.1.eq_of_same_members _ _ (fun x => (read x).trans (hC x).symm)
  obtain ⟨L,hl,all⟩ := complete G (fn0_of_function_l (ZF.modelsKP Z) fg)
  obtain ⟨x,hx⟩ := ultra.2.1 L hl
  refine ⟨x,ultra.1.1 L hl x hx,fun i B ib => ?_⟩
  obtain ⟨A,_,ia⟩ := fg.2.2 i (hf.input_mem_of_pairMember ib)
  obtain ⟨E,ie,hA⟩ := ((law i A).mp ia).2
  have eq := hf.1.2 i B E ib ie
  subst E
  exact ((hA x).mp (all i A ia x hx)).2

variable (C : M.Models ZFC)
local_alias "ZC" => ZFC.models_zf_l C
local_alias "K" => kp_pair_l (ZF.modelsKP ZC)

include C in
/-- Pick representatives, filling unoccupied rows by the default B₀. -/
theorem representatives {S T F B₀ : M.Domain} (default' : M.mem B₀ S) :
    ∃ H, Fn0_d (M := M) T S H ∧ ∀ t B, Rd_entry_d (M := M) t B H →
      ∀ A, M.mem A S → Rd_entry_d (M := M) A t F → Rd_entry_d (M := M) B t F := by
  let ρ : Env M 2 := ⟨fun i => [S,F].get i,fun _ => S⟩
  let φ : BinarySchema 2 := {code := closedₛ (Formula.forallMem (.bound 2)
    (.imp (rd_entry0_m .newest (.bound 2) (.bound 4))
      (rd_entry0_m (.bound 1) (.bound 2) (.bound 4))))}
  have sat t B : φ.denote ρ t B ↔ ∀ A, M.mem A S →
      Rd_entry_d (M := M) A t F → Rd_entry_d (M := M) B t F := by
    simp only [φ,schema_eval,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l ZC.1]
    rfl
  obtain ⟨H,h,law⟩ := ZFC.uniformize_formula_l K C φ ρ (X := T) (Y := S) (by
    intro t _
    by_cases used : ∃ A, M.mem A S ∧ Rd_entry_d (M := M) A t F
    · obtain ⟨A,ha,at'⟩ := used
      exact ⟨A,ha,(sat t A).mpr (fun _ _ _ => at')⟩
    exact ⟨B₀,default',(sat t _).mpr (fun A ha edge => (used ⟨A,ha,edge⟩).elim)⟩)
  exact ⟨H,fn0_of_function_l (ZF.modelsKP ZC) h,fun t B edge => (sat t B).mp (law t B edge)⟩

variable {P U : M.Domain} {J : M.Domain → Prop}
    (ord : Cond_order_d M P U P) (g : Generic_d M P U P J)
local_alias "E" => extension_l M Z P U P J
local_alias "ZE" => preserves_zf_l ord Z g
variable (e : FullMap M E) (ground : ∀ x, Gval_d M P U P J x (e.map x))
include ord g ground

/-- A ground table classifies membership in any extension set. -/
theorem truth_table {T : M.Domain} (pow : M.IsPowerSetOf T P) (S : M.Domain) (ν : E.Domain) :
    ∃ F, Fn0_d (M := M) S T F ∧ ∀ B t, Rd_entry_d (M := M) B t F →
      (E.mem (e.map B) ν ↔ ∃ p, J p ∧ M.mem p t) := by
  obtain ⟨b,gb⟩ := g.inhabited
  obtain ⟨k,checks,_,_⟩ := check_map_l ord Z g gb
  have eq : k = e.map := funext fun x => (gval_check_map_l ord Z g gb k checks _ _).mp (ground x)
  subst k
  obtain ⟨τ,_,val⟩ := value_name_l ν
  obtainₛ (point) F,ff,law := ⟪B ∈ S ↦ t ∈ T | ∀ p, p ∈ t ↔ p ∈ P ∧
    ∃ s, check_sat_l(b,B,s) ∧ mem_force_sat_l(P,U,P,p,s,τ)⟫ using I
  case value =>
    intro B _
    obtainₛ t,ht := ⟪p ∈ P | ∃ s, check_sat_l(b,B,s) ∧ mem_force_sat_l(P,U,P,p,s,τ)⟫
    exact ⟨t,(pow t).mpr (fun p hp => ((ht p).mp hp).1),ht,
      fun y hy => Z.1.eq_of_same_members _ _ (fun p => (ht p).trans (hy p).symm)⟩
  refine ⟨F,fn0_of_function_l (ZF.modelsKP Z) ff,fun B t edge => ?_⟩
  have row := ((law B t).mp edge).2
  constructor
  · intro h
    obtain ⟨s,cs,_⟩ := zf_check_l M Z (g.proper b gb).1 B
    obtain ⟨p,gp,force⟩ := (qval_mem_forcing_l ord Z g (checks B s cs) val).mpr h
    exact ⟨p,gp,(row p).mpr ⟨(g.proper p gp).1,s,cs,force⟩⟩
  · rintro ⟨p,gp,hp⟩
    obtain ⟨_,s,cs,force⟩ := (row p).mp hp
    exact (qval_mem_forcing_l ord Z g (checks B s cs) val).mp ⟨p,gp,force⟩

omit ord g ground in
/-- Exact old trace, including the requirement that μ contains no
objects outside the ground power set. -/
def OldTrace (k : FullMap M D) (X μ : M.Domain) (ν : D.Domain) : Prop :=
  ∀ B, M.mem B μ ↔ M.MemberSubset B X ∧ D.mem (k.map B) ν

include C in
/-- The old trace exists as a set of M, with no assumption that its
name or the list of all ultrafilters was fixed in advance. -/
theorem old_trace {T X : M.Domain} (pow : M.IsPowerSetOf T P) {ν : E.Domain}
    (ultra : FilterZF.Maximal_d (ℳ := E) (e.map X) ν)
    (complete : CompleteOn (M := E) (e.map T) ν) :
    ∃ μ, OldTrace e X μ ν := by
  obtain ⟨S,s⟩ := ZF.exists_powerSet Z X
  obtain ⟨F,f,read⟩ := truth_table Z ord g e ground pow S ν
  obtain ⟨H,h,reps⟩ := representatives C (T := T) (F := F) ((s X).mpr (fun _ u => u))
  have eh := (fe_fn_image_l Z.1 ZE.1 e.map e.inj e.full T S H).mp h
  obtain ⟨v,hv,point⟩ := simultaneous ZE ultra complete eh (by
    intro B hb
    obtain ⟨b,bb,rfl⟩ := (e.full S B).mp hb
    exact mapped_sub e ((s b).mp bb))
  obtain ⟨x,_,rfl⟩ := (e.full X v).mp hv
  obtainₛ μ,m := ⟪B ∈ S | ∃ t Y, rd_entry0_sat_l(B,t,F) ∧ rd_entry0_sat_l(t,Y,H) ∧ x ∈ Y⟫
  refine ⟨μ,fun B => ?_⟩
  rw [m B,s B]
  refine and_congr_right (fun hB => ?_)
  have same t Y (bt : Rd_entry_d (M := M) B t F) (ty : Rd_entry_d (M := M) t Y H) :
      M.mem x Y ↔ E.mem (e.map B) ν := by
    have yt := reps t Y ty B ((s B).mpr hB) bt
    exact e.mem.symm.trans ((point _ _ (mapped_edge e ty)).trans
      ((read Y t yt).trans (read B t bt).symm))
  constructor
  · rintro ⟨t,Y,bt,ty,hx⟩
    exact (same t Y bt ty).mp hx
  · intro hb
    obtain ⟨t,ht,bt⟩ := f.2.1 B ((s B).mpr hB)
    obtain ⟨Y,_,ty⟩ := h.2.1 t ht
    exact ⟨t,Y,bt,ty,(same t Y bt ty).mpr hb⟩

omit ord g ground
variable (k : FullMap M D) (Z' : D.Models ZF) {X μ : M.Domain} {ν : D.Domain}
    (tr : OldTrace k X μ ν)
    (ultra : FilterZF.Maximal_d (ℳ := D) (k.map X) ν)
include Z tr ultra

include Z' in
/-- Restriction preserves maximality among proper filters in M. -/
theorem OldTrace.maximal : FilterZF.Maximal_d (ℳ := M) X μ := by
  have proper : FilterZF.Proper_d (ℳ := M) μ := by
    intro B hb
    obtain ⟨y,hy⟩ := ultra.2.1 _ ((tr B).mp hb).2
    obtain ⟨x,hx,_⟩ := (k.full _ _).mp hy
    exact ⟨x,hx⟩
  have up {A B} (ha : M.mem A μ) (ab : M.MemberSubset A B) (bx : M.MemberSubset B X) :
      M.mem B μ :=
    (tr B).mpr ⟨bx,ultra.1.2.2.1 _ _ ((tr A).mp ha).2 (mapped_sub k ab) (mapped_sub k bx)⟩
  refine FilterZF.maximal_of_decides_d (ZF.modelsKP Z)
    ⟨fun B h => ((tr B).mp h).1,(tr X).mpr ⟨fun _ h => h,ultra.1.2.1⟩,
      fun _ _ h => up h,?_⟩ proper ?_
  · intro A B ha hb
    obtainₛ R,hr := ⟪x ∈ A | x ∈ B⟫
    have ax := ((tr A).mp ha).1
    obtain ⟨L,hl,la,lb⟩ := ultra.1.2.2.2 _ _ ((tr A).mp ha).2 ((tr B).mp hb).2
    have rx : M.MemberSubset R X := fun x h => ax x ((hr x).mp h).1
    refine ⟨R,(tr R).mpr ⟨rx,ultra.1.2.2.1 L _ hl ?_ (mapped_sub k rx)⟩,
      fun x h => ((hr x).mp h).1,fun x h => ((hr x).mp h).2⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (k.full A y).mp (la y hy)
    exact k.mem.mpr ((hr x).mpr ⟨hx,k.mem.mp (lb _ hy)⟩)
  · intro B R bx diff
    have rx : M.MemberSubset R X := fun x hx => ((diff x).mp hx).1
    have neg : ∀ y, D.mem y (k.map R) ↔ D.mem y (k.map X) ∧ ¬ D.mem y (k.map B) := by
      intro y
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := (k.full R y).mp h
        exact ⟨k.mem.mpr (rx x hx),fun b => ((diff x).mp hx).2 (k.mem.mp b)⟩
      · rintro ⟨hy,nb⟩
        obtain ⟨x,hx,rfl⟩ := (k.full X y).mp hy
        exact k.mem.mpr ((diff x).mpr ⟨hx,fun b => nb (k.mem.mpr b)⟩)
    obtain ⟨S,pow⟩ := ZF.exists_powerSet Z' (k.map X)
    exact (FilterZF.maximal_decides_d (ZF.modelsKP Z') pow ultra (mapped_sub k bx) neg).imp
      (fun b => (tr B).mpr ⟨bx,b⟩) (fun r => (tr R).mpr ⟨rx,r⟩)

include Z' in
/-- Intersect an old family internally. A new large common refinement
is enough, since the old intersection itself is an old superset. -/
theorem OldTrace.complete {T : M.Domain}
    (closed : CompleteOn (M := D) (k.map T) ν) : CompleteOn (M := M) T μ := by
  intro F fn
  have ef := (fe_fn_image_l Z.1 Z'.1 k.map k.inj k.full T μ F).mp fn
  have large : Fn0_d (M := D) (k.map T) ν (k.map F) := ef.retarget_l (by
    intro i b ib
    obtain ⟨B,hB,rfl⟩ := (k.full μ b).mp (ef.bound_l ib).2
    exact ((tr B).mp hB).2)
  obtain ⟨L,hl,all⟩ := closed _ large
  obtainₛ A,ha := ⟪x ∈ X | ∀ i B, rd_entry0_sat_l(i,B,F) → x ∈ B⟫
  have ax : M.MemberSubset A X := fun x hx => ((ha x).mp hx).1
  refine ⟨A,(tr A).mpr ⟨ax,ultra.1.2.2.1 L _ hl ?_ (mapped_sub k ax)⟩,
    fun i B ib x hx => ((ha x).mp hx).2 i B ib⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (k.full X y).mp (ultra.1.1 L hl y hy)
  exact k.mem.mpr ((ha x).mpr ⟨hx,fun i B ib => k.mem.mp (all _ _ (mapped_edge k ib) _ hy)⟩)

end UltimateL.Sealing.Measure
