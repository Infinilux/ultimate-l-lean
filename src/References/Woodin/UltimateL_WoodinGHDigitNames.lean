import UltimateL_WoodinGHRealNames

/-! A single digit names any possible member of a bounded variable. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R C E : M.Domain} (real : Baire_d J w R)

set_predicate GhLookup / ghLookup_m (o E x a) in M :=
  ⟪∃ i, rd_entry0_sat_l(o,i,x) ∧ rd_entry0_sat_l(i,a,E)⟫

def GhDiscrete (w : M.Domain) (f : M.Domain → M.Domain) : Prop :=
  ∀ x, Fn0_d w w x → ∃ n, M.mem n w ∧ ∀ y, Fn0_d w w y →
    GhNear (M := M) n x y → f x = f y

def GhLabels (w C : M.Domain) (f : M.Domain → M.Domain) : Prop :=
  GhName (M := M) w C f ∧ GhDiscrete (M := M) w f ∧
    ∀ a, M.mem a C → ∃ x, Fn0_d w w x ∧ f x = a

include real in
theorem gh_labels :
    ∃ C f, GhDigitRange (M := M) w C ∧ GhLabels (M := M) w C f := by
  obtain ⟨C,E,range,oe,ef,surj⟩ := gh_digit_range Z real.1
  obtain ⟨o,_,ow⟩ := real.1.1.1
  obtain ⟨n,s,nw⟩ := real.1.1.2 o ow
  have uniq x (xf : Fn0_d w w x) a b (h : GhLookup (M := M) o E x a)
      (k : GhLookup (M := M) o E x b) : a = b := by
    obtain ⟨i,oi,ia⟩ := h
    obtain ⟨j,oj,jb⟩ := k
    obtain rfl := (fn0_function_l K xf).1.2 _ _ _ oi oj
    exact (fn0_function_l K ef).1.2 _ _ _ ia jb
  let φ : BinarySchema 2 := ⟨closedₛ ghLookup_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [o,E].get i,fun _ => w⟩
  obtain ⟨f,read,law⟩ := gh_reading_make Z real φ ρ
    (Fin.cases (od_ordinal_l Z ((real.1.isOrdinal K).mem ow)) (Fin.cases oe (fun i => i.elim0)))
    (S := GhLookup (M := M) o E) (by
      intro x a
      simp only [φ,schema_eval,ghLookup_sat_l Z.1]
      rfl) (by
        intro x xf
        obtain ⟨i,iw,oi⟩ := xf.2.1 o ow
        obtain ⟨a,_,ia⟩ := ef.2.1 i iw
        exact ⟨a,⟨i,oi,ia⟩,fun b => uniq x xf a b ⟨i,oi,ia⟩⟩)
  have disc : GhDiscrete (M := M) w f := by
    intro x xf
    obtain ⟨i,oi,ia⟩ := law x xf
    exact ⟨n,nw,fun y yf near => uniq y yf _ _ ⟨i,(near o s.predecessor_mem i).mp oi,ia⟩ (law y yf)⟩
  refine ⟨C,f,range,⟨read,?_,?_⟩,disc,?_⟩
  · intro x xf a
    obtain ⟨m,mw,h⟩ := disc x xf
    exact ⟨m,mw,fun y yf p => by rw [h y yf p]⟩
  · intro x xf
    obtain ⟨_,_,ia⟩ := law x xf
    exact range.1 _ (ef.bound_l ia).2
  · intro a ac
    obtain ⟨i,iw,ia⟩ := surj a ac
    obtain ⟨x,xf,h⟩ := ZF.exists_constantFunction Z J (source := w) iw
    have fx := fn0_of_function_l K xf
    exact ⟨x,fx,uniq x fx _ _ (law x fx) ⟨i,(h o i).mpr ⟨ow,rfl⟩,ia⟩⟩

#print axioms gh_labels
end UltimateL.Intro.RankMarker
