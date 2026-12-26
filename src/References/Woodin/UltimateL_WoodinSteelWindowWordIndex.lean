import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasurePoolQuotients

/-! Serialize the finite strings on every pointwise copy using a single
injection on finite strings of naturals. The serialization is an internal
set function and also handles models with nonstandard finite lengths. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate SteelWordNumber / steelWordNumber_m (w d Q t n) in M :=
  ⟪∃ l ∈ w, ∃ f, Fn0_d(l,w,f) ∧
    (∀ i k, rd_entry0_sat_l(i,k,f) ↔ ∃ a, rd_entry0_sat_l(i,a,t) ∧ rd_entry0_sat_l(a,k,d)) ∧
    rd_entry0_sat_l(f,n,Q)⟫

include Z in
/-- The outer existential fixes the natural-word dictionary before all
alphabets and row codings. Every individual word number is then forced
by its sequence of row numbers, with no further arbitrary choice. -/
theorem steel_fixed_word_dictionary {w : M.Domain} (hw : M.IsOmega w) :
    ∃ Q, ∀ {X S d}, Fseq_space_d I w X S → M.IsSetInjectionFromTo I d X w →
      ∃ c, M.IsSetInjectionFromTo I c S w ∧
        ∀ t n, Rd_entry_d t n c ↔ M.mem t S ∧ SteelWordNumber (M:=M) w d Q t n := by
  let K := ZF.modelsKP Z
  obtain ⟨idw,identity⟩ := ZF.exists_inclusionInjection Z I (source:=w) (target:=w) (fun _ h => h)
  obtain ⟨N,natwords,Q,qn⟩ := ZF.fseq_countable_space_l I Z hw ⟨idw,identity⟩
  refine ⟨Q,?_⟩
  intro X S d words idx
  have same_serial {t f g : M.Domain} {l m : M.Domain}
      (hf : Fn0_d l w f) (hg : Fn0_d m w g)
      (a : ∀ i k, Rd_entry_d i k f ↔ ∃ v, Rd_entry_d i v t ∧ Rd_entry_d v k d)
      (b : ∀ i k, Rd_entry_d i k g ↔ ∃ v, Rd_entry_d i v t ∧ Rd_entry_d v k d) : f = g :=
    (fn0_function_l K hf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K hg).1.1
      (fun i k => (a i k).trans (b i k).symm)
  have read_back {l t f t' : M.Domain} (ft : M.IsSetFunctionFromTo I t l X)
      (a : ∀ i k, Rd_entry_d i k f ↔ ∃ b, Rd_entry_d i b t ∧ Rd_entry_d b k d)
      (b : ∀ i k, Rd_entry_d i k f ↔ ∃ v, Rd_entry_d i v t' ∧ Rd_entry_d v k d) :
      ∀ i v, Rd_entry_d i v t → Rd_entry_d i v t' := by
    intro i v iv
    obtain ⟨k,_,vk⟩ := idx.1.2.2 v (ft.output_mem_of_pairMember iv)
    obtain ⟨v',iv',vk'⟩ := (b i k).mp ((a i k).mpr ⟨v,iv,vk⟩)
    exact (idx.2 v' v k vk' vk) ▸ iv'
  obtainₛ c, fn, law := ⟪t ∈ S ↦ n ∈ w | SteelWordNumber(w,d,Q,t,n)⟫ using I
  case total =>
    intro t ts
    obtain ⟨l,lw,ft⟩ := (words t).mp ts
    obtain ⟨f,ff,edges⟩ := ZF.exists_compositionFunction Z I ft idx.1
    obtain ⟨n,_,fn⟩ := qn.1.2.2 f ((natwords f).mpr ⟨l,lw,ff⟩)
    refine ⟨n,l,lw,f,fn0_of_function_l K ff,?_,fn⟩
    intro i k
    exact (edges i k).trans ⟨And.right,fun h => ⟨ft.input_mem_of_pairMember h.choose_spec.1,h⟩⟩
  case unique =>
    rintro t _ n m ⟨l,_,f,ff,fv,fn⟩ ⟨k,_,g,gg,gv,gm⟩
    obtain rfl := same_serial ff gg fv gv
    exact qn.1.1.2 f n m fn gm
  case bound =>
    rintro t n _ ⟨l,_,f,_,_,fn⟩
    exact qn.1.output_mem_of_pairMember fn
  refine ⟨c,⟨fn,?_⟩,law⟩
  intro t u n tn un
  obtain ⟨ts,l,_,f,_,a,fn⟩ := (law t n).mp tn
  obtain ⟨us,m,_,g,_,b,gn⟩ := (law u n).mp un
  obtain rfl := qn.2 f g n fn gn
  obtain ⟨lt,_,ft⟩ := (words t).mp ts
  obtain ⟨lu,_,fu⟩ := (words u).mp us
  exact ft.1.1.eq_of_pairMember_iff Z.1 fu.1.1
    (fun i v => ⟨read_back ft a b i v,read_back fu b a i v⟩)

/-- Finite candidates from different windows receive the same numbers if
their coordinates have the same row codes. The two words need not be the
same ground set or use the same pointwise image alphabet. -/
theorem steel_word_number_congr {w d d' Q t u : M.Domain}
    (codes : ∀ i k, (∃ a, Rd_entry_d i a t ∧ Rd_entry_d a k d) ↔
      (∃ b, Rd_entry_d i b u ∧ Rd_entry_d b k d')) :
    ∀ n, SteelWordNumber (M:=M) w d Q t n ↔ SteelWordNumber (M:=M) w d' Q u n := by
  intro n
  constructor
  · rintro ⟨l,lw,f,ff,edges,fn⟩
    exact ⟨l,lw,f,ff,fun i k => (edges i k).trans (codes i k),fn⟩
  · rintro ⟨l,lw,f,ff,edges,fn⟩
    exact ⟨l,lw,f,ff,fun i k => (edges i k).trans (codes i k).symm,fn⟩

#print axioms steel_fixed_word_dictionary
#print axioms steel_word_number_congr
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
