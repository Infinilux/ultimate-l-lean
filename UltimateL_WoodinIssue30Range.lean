import UltimateL_WoodinGHGraphTest
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Bounded

/-! Issue 30: the actual bounded .range verification has pointwise
answers. Replacing them by one set-function is precisely uniformization,
not a consequence of the choice of a name for each real.  All functions
below belong to the object model. No well-foundedness assumption on M. -/
namespace UltimateL.Intro.RankMarker.Issue30Range
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative
open Internal Descriptive Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {R B N F : M.Domain}

def RealRelation (R B : M.Domain) : Prop :=
  ∀ a, M.mem a B → ∃ p t, M.mem p R ∧ M.mem t R ∧ KPair_d M a p t

def Uniformizer (R B : M.Domain) : Prop :=
  ∃ G, M.IsSetFunctionFromTo J G R R ∧
    ∀ t p, Rd_entry_d t p G → Rd_entry_d p t B

/-- One *actual* response for the first bounded existential in
    Ri_image_bounds_d .range B B R, simultaneous for all t ∈ R.
    The other bounded existential may repeat the first one. -/
def GlobalRangeAnswers (R B : M.Domain) : Prop :=
  ∃ G, M.IsSetFunctionFromTo J G R B ∧
    ∀ t a, Rd_entry_d t a G → ∃ b, M.mem b B ∧ Ri_value_d .range B a b t

theorem range_pointwise (rel : RealRelation (M:=M) R B)
    (total : ∀ t, M.mem t R → ∃ p, Rd_entry_d p t B) :
    Ri_image_d .range B B R := by
  intro t
  constructor
  · intro tr
    obtain ⟨p,a,hp,ab⟩ := total t tr
    exact ⟨a,ab,a,ab,p,hp⟩
  rintro ⟨a,ab,b,_,p,h⟩
  obtain ⟨q,u,_,ur,qau⟩ := rel a ab
  exact (kpair_injective_l M qau h).2 ▸ ur

set_option maxHeartbeats 1100000 in
theorem global_answers_iff_uniformizer (rel : RealRelation (M:=M) R B) :
    GlobalRangeAnswers Z R B ↔ Uniformizer Z R B := by
  constructor
  · rintro ⟨G,fn,good⟩
    obtainₛ (point) H,hf,read := ⟪t ∈ R ↦ p ∈ R |
      ∃ a ∈ B, rd_entry0_sat_l(t,a,G) ∧ kpair0_sat_l(a,p,t)⟫ using J
    case value =>
      intro t tr
      obtain ⟨a,ab,ta⟩ := fn.2.2 t tr
      obtain ⟨_,_,p,hp⟩ := good t a ta
      obtain ⟨q,u,qr,_,qu⟩ := rel a ab
      refine ⟨p,(kpair_injective_l M qu hp).1 ▸ qr,⟨a,ab,ta,hp⟩,?_⟩
      rintro b ⟨c,_,tc,hc⟩
      obtain rfl := fn.1.2 t a c ta tc
      exact (kpair_injective_l M hp hc).1
    refine ⟨H,hf,?_⟩
    intro t p tp
    obtain ⟨_,a,ab,_,ap⟩ := (read t p).mp tp
    exact ⟨a,ap,ab⟩
  rintro ⟨G,fn,good⟩
  obtainₛ (point) H,hf,read := ⟪t ∈ R ↦ a ∈ B |
    ∃ p ∈ R, rd_entry0_sat_l(t,p,G) ∧ kpair0_sat_l(a,p,t)⟫ using J
  case value =>
    intro t tr
    obtain ⟨p,pr,tp⟩ := fn.2.2 t tr
    obtain ⟨a,hp,ab⟩ := good t p tp
    refine ⟨a,ab,⟨p,pr,tp,hp⟩,?_⟩
    rintro c ⟨q,_,tq,hq⟩
    obtain rfl := fn.1.2 t p q tp tq
    exact kpair_unique_l M Z.1 hp hq
  refine ⟨H,hf,?_⟩
  intro t a ta
  obtain ⟨_,p,_,_,hp⟩ := (read t a).mp ta
  exact ⟨a,hf.output_mem_of_pairMember ta,p,hp⟩

include Z in
/-- True instance of the same .range formula occurring in rd_step_m. -/
theorem range_matrix_true (rel : RealRelation (M:=M) R B)
    (total : ∀ t, M.mem t R → ∃ p, Rd_entry_d p t B) :
    Formula.satisfies (⟨Fin.cases B (fun _ => R),fun _ => R⟩ : Env M 2)
      (rd_graph_m .range (.bound 0) (.bound 0) (.bound 0) (.bound 1)) := by
  exact (ri_image_sat_l K _ .range (.bound 0) (.bound 0) (.bound 1)).mpr
    (range_pointwise rel total)

/-- Even when the response gives only an arbitrary real *name* for
    the pair, evaluating that name with the given map suffices. -/
def NamedAnswers (R B F : M.Domain) : Prop :=
  ∃ G, M.IsSetFunctionFromTo J G R R ∧
    ∀ t c, Rd_entry_d t c G → ∃ a, M.mem a B ∧ Rd_entry_d c a F ∧
      ∃ b, M.mem b B ∧ Ri_value_d .range B a b t

set_option maxHeartbeats 1100000 in
theorem named_answers_uniformize (rel : RealRelation (M:=M) R B)
    (fn : M.IsSetFunctionFromTo J F R N) (h : NamedAnswers Z R B F) :
    Uniformizer Z R B := by
  apply (global_answers_iff_uniformizer Z rel).mp
  obtain ⟨G,fg,good⟩ := h
  obtainₛ (point) H,hf,read := ⟪t ∈ R ↦ a ∈ B |
    ∃ c ∈ R, rd_entry0_sat_l(t,c,G) ∧ rd_entry0_sat_l(c,a,F)⟫ using J
  case value =>
    intro t tr
    obtain ⟨c,cr,tc⟩ := fg.2.2 t tr
    obtain ⟨a,ab,ca,_⟩ := good t c tc
    refine ⟨a,ab,⟨c,cr,tc,ca⟩,?_⟩
    rintro w ⟨d,_,td,dw⟩
    obtain rfl := fg.1.2 t c d tc td
    exact fn.1.2 c a w ca dw
  refine ⟨H,hf,?_⟩
  intro t a ta
  obtain ⟨_,c,_,tc,ca⟩ := (read t a).mp ta
  obtain ⟨b,_,cb,answer⟩ := good t c tc
  exact (fn.1.2 c b a cb ca) ▸ answer

theorem no_uniform_named_answers (rel : RealRelation (M:=M) R B)
    (total : ∀ t, M.mem t R → ∃ p, Rd_entry_d p t B)
    (no : ¬ Uniformizer Z R B) (fn : M.IsSetFunctionFromTo J F R N) :
    Formula.satisfies (⟨Fin.cases B (fun _ => R),fun _ => R⟩ : Env M 2)
      (rd_graph_m .range (.bound 0) (.bound 0) (.bound 0) (.bound 1)) ∧
      ¬ NamedAnswers Z R B F :=
  ⟨range_matrix_true Z rel total,fun h => no (named_answers_uniformize Z rel fn h)⟩

#print axioms range_pointwise
#print axioms global_answers_iff_uniformizer
#print axioms range_matrix_true
#print axioms named_answers_uniformize
#print axioms no_uniform_named_answers
end UltimateL.Intro.RankMarker.Issue30Range
