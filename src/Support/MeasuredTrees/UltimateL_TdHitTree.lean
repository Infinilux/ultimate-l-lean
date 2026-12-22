import UltimateL_TdBaseHit
import YesMetaZFC.SetTheory.CollectionChoice

/-!
# A single tree of simultaneous descent tests

Select one internal descent for every real outside the represented set.
A word belongs to the tree when every prefix passes the last comparison
for every selected descent whose real extends that prefix. The first
comparison uses the labels of prefixes of lengths 1 and 2. This shift
lets the two values be read from the last two letters of the word.
-/

namespace UltimateL.Sealing.Measure.BaseHit

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

/-- A witness to the Steel bad-branch test, with its graph exposed. -/
set_predicate Witness / witness_m (w X Q p G y F) in M :=
  ⟪∃ Y B, Formula.satisfies_isOrdinal_iff(Y) ∧ fn0_sat_l(w,B,F) ∧
    (∀ n ∈ w, ∀ f, rd_entry0_sat_l(n,f,F) → fn0_sat_l(X,Y,f)) ∧
    ∀ n ∈ w, ∀ m ∈ w, Step(Q,y,n,m) → ∀ f h μ, rd_entry0_sat_l(n,f,F) →
      rd_entry0_sat_l(m,h,F) → rd_entry0_sat_l(m,μ,G) → Drops(μ,p,f,h)⟫

/-- Internal choice is made once, independently of the real tested by the tower. -/
theorem choose_witnesses (C : M.Models ZFC) {w R A κ : M.Domain}
    (d : RQNodeData (M := M) w R A κ) :
    ∃ B Y J, Fn0_d (M := M) B Y J ∧
      (∀ y, M.mem y B ↔ M.mem y R ∧ ¬ M.mem y A) ∧
      ∀ y F, Rd_entry_d (M := M) y F J → Witness (M := M) w d.X d.Q d.p d.G y F := by
  let Z := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ B, hB := ⟪y ∈ R | y ∉ A⟫
  let ρ : Env M 5 := ⟨fun i => [w,d.X,d.Q,d.p,d.G].get i, fun _ => w⟩
  let φ : BinarySchema 5 := {code := closedₛ
    (witness_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest)}
  have read y F : φ.denote ρ y F ↔ Witness (M := M) w d.X d.Q d.p d.G y F := by
    exact witness_sat_l Z.1 ((ρ.push y).push F)
      (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
  obtain ⟨Y, J, fn, law⟩ := ZFC.collect_choice_l I C φ ρ B (by
    intro y hy
    obtain ⟨yr, ya⟩ := (hB y).mp hy
    have bad : BadBranch (M := M) w d.X d.Q d.p d.G y :=
      Classical.byContradiction fun neg => ya ((d.test y yr).mpr neg)
    obtain ⟨U,V,F,h⟩ := bad
    exact ⟨F, (read _ _).mpr ⟨U,V,h⟩⟩)
  exact ⟨B,Y,J,fn0_of_function_l (ZF.modelsKP Z) fn,hB,
    fun y F e => (read y F).mp (law y F e)⟩

/-- The value at letter `i` of the rank function indexed by the label of `s`. -/
set_predicate Height / height_m (L F s v i α) in M :=
  ⟪∃ l f a, rd_entry0_sat_l(s,l,L) ∧ rd_entry0_sat_l(l,f,F) ∧
    rd_entry0_sat_l(i,a,v) ∧ rd_entry0_sat_l(a,α,f)⟫

/-- The comparison at the end of an `n`-letter word. It is vacuous for `n < 2`. -/
set_predicate Top / top_m (w L J n t v) in M :=
  ⟪∀ y F, rd_entry0_sat_l(y,F,J) → t ⊆ y →
    ∀ i ∈ w, ∀ k ∈ w, Formula.satisfies_isSuccessor_iff(k,i) →
      Formula.satisfies_isSuccessor_iff(n,k) →
      ∀ s, fn0_sat_l(k,w,s) → s ⊆ t →
      ∀ α β, Height(L,F,s,v,i,α) → Height(L,F,t,v,k,β) → β ∈ α⟫

/-- Test all prefixes, so that passage to a shorter node preserves admission. -/
set_predicate Allowed / allowed_m (w X Q L J q) in M :=
  ⟪∀ n ∈ w, ∀ s v r, fn0_sat_l(n,w,s) → fn0_sat_l(n,X,v) → fn0_sat_l(n,Q,r) →
    Td_zip_d(s,v,r) → r ⊆ q → Top(w,L,J,n,s,v)⟫

section
variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Separation in the full internal word space. -/
theorem tree_exists (w X Q L J S : M.Domain) :
    ∃ D, Tree_d (M := M) S D ∧
      ∀ q, M.mem q D ↔ M.mem q S ∧ Allowed (M := M) w X Q L J q := by
  obtainₛ D, hD := ⟪q ∈ S | Allowed(w,X,Q,L,J,q)⟫
  refine ⟨D, ⟨fun q h => ((hD q).mp h).1, ?_⟩, hD⟩
  intro q hq r hr sub
  refine (hD r).mpr ⟨hr, ?_⟩
  intro n hn s v u fs fv fu zip ur
  exact ((hD q).mp hq).2 n hn s v u fs fv fu zip (fun z hz => sub z (ur z hz))

theorem same_length {n X s t : M.Domain} (fs : Fn0_d (M := M) n X s)
    (ft : Fn0_d (M := M) n X t) (sub : M.MemberSubset s t) : s = t := by
  refine Fn0_d.ext_l Z.1 fs ft ?_
  intro i hi
  obtain ⟨a, _, e⟩ := fs.2.1 i hi
  exact ⟨a, e, e.elim fun r h => ⟨r,h.1,sub r h.2⟩⟩

theorem prefix_mono {i j n X s t x : M.Domain}
    (fs : Fn0_d (M := M) i X s) (ft : Fn0_d (M := M) j X t)
    (fx : Fn0_d (M := M) n X x)
    (sx : M.MemberSubset s x) (tx : M.MemberSubset t x)
    (ij : M.MemberSubset i j) : M.MemberSubset s t := by
  let kp := ZF.modelsKP Z
  have ff := fn0_function_l kp fx
  have ff₀ := fn0_function_l kp ft
  have ffr := fn0_function_l kp fs
  exact ds_prefix_mono_l I ffr ff₀.1 ((ds_restrict_iff_l I ffr ff.1).mpr sx)
    ((ds_restrict_iff_l I ff₀ ff.1).mpr tx) ij

theorem pred_unique {n i k : M.Domain}
    (ok : M.IsOrdinal k) (si : M.SuccessorOf n i) (sk : M.SuccessorOf n k) :
    i = k := by
  rcases (si k).mp sk.predecessor_mem with ki | eq
  · rcases (sk i).mp si.predecessor_mem with ik | eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) k (ok.transitive i ik k ki)).elim
    · exact Z.1.eq_of_same_members _ _ eq
  · exact (Z.1.eq_of_same_members _ _ eq).symm

omit Z in
/-- A shorter word has all its indices in the domain of the longer one. -/
theorem dom_sub {i j X s t : M.Domain}
    (fs : Fn0_d (M := M) i X s) (ft : Fn0_d (M := M) j X t)
    (st : M.MemberSubset s t) : M.MemberSubset i j := by
  intro a ha
  obtain ⟨b, _, r, p, h⟩ := fs.2.1 a ha
  exact (ft.bound_l (show Rd_entry_d (M := M) a b t from ⟨r,p,st r h⟩)).1

/-- At a successor length, only the newest comparison needs a fresh proof. -/
theorem allowed_snoc {w X Q L J k n q₀ t v q : M.Domain}
    (hw : M.IsOmega w) (sn : M.SuccessorOf n k)
    (fq₀ : Fn0_d (M := M) k Q q₀) (ft : Fn0_d (M := M) n w t)
    (fv : Fn0_d (M := M) n X v) (fq : Fn0_d (M := M) n Q q)
    (zip : Td_zip_d (M := M) t v q) (sub : M.MemberSubset q₀ q)
    (prev : Allowed (M := M) w X Q L J q₀)
    (now : Top (M := M) w L J n t v) : Allowed (M := M) w X Q L J q := by
  intro j hj s u r fs fu fr zr rq
  have jn := dom_sub fr fq rq
  by_cases h : M.mem k j
  · have nj : M.MemberSubset n j := by
      intro a ha
      rcases (sn a).mp ha with ak | ak
      · exact (hw.members_areOrdinals (ZF.modelsKP Z) j hj).transitive k h a ak
      · exact (Z.1.eq_of_same_members _ _ ak).symm ▸ h
    have eq := Z.1.eq_of_same_members j n fun a => ⟨jn a, nj a⟩
    subst j
    obtain ⟨st,uv⟩ := (zr.subset_l Z fs fu fr zip).mp rq
    have es := same_length Z fs ft st
    have eu := same_length Z fu fv uv
    subst s u
    exact now
  · have jk : M.MemberSubset j k := by
      intro a ha
      rcases (sn a).mp (jn a ha) with ak | ak
      · exact ak
      · exact (h ((Z.1.eq_of_same_members _ _ ak) ▸ ha)).elim
    exact prev j hj s u r fs fu fr zr (prefix_mono Z fr fq₀ fq rq sub jk)
end

end UltimateL.Sealing.Measure.BaseHit
