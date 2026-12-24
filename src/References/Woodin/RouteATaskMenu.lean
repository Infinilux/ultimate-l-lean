import RouteASelectResponses
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
def Hit (T y : M.Domain) := ∃ i, Rd_entry_d i y T

/-- Merge two internally indexed lists using the original real coding
indices f,g. Equality of the actual range, no extraneous tasks. -/
theorem interleave {U w z o f g L N : M.Domain} (hw : M.IsOmega w) (zw : M.mem z w)
    (ow : M.mem o w) (zo : o≠z) (idx : Kc_index_d J w f g)
    (fl : M.IsSetFunctionFromTo J L w U) (fn : M.IsSetFunctionFromTo J N w U) :
    ∃ T, M.IsSetFunctionFromTo J T w U ∧ ∀ y, Hit T y ↔ Hit L y ∨ Hit N y := by
  obtainₛ (point) T,tf,rows := ⟪s ∈ w ↦ y ∈ U | ∃ i ∈ w, ∃ j ∈ w,
    rd_entry0_sat_l(s,i,f) ∧ rd_entry0_sat_l(s,j,g) ∧
    ((i = z ∧ rd_entry0_sat_l(j,y,L)) ∨ (i ≠ z ∧ rd_entry0_sat_l(j,y,N)))⟫ using J
  case value =>
    intro s sw
    obtain ⟨i,iw,si⟩ := idx.fst.2.1 s sw
    obtain ⟨j,jw,sj⟩ := idx.snd.2.1 s sw
    by_cases eq : i=z
    · obtain ⟨y,yu,jy⟩ := fl.2.2 j jw
      refine ⟨y,yu,⟨i,iw,j,jw,si,sj,.inl ⟨eq,jy⟩⟩,?_⟩
      rintro y' ⟨i',_,j',_,si',sj',h⟩
      obtain rfl := (fn0_function_l K idx.snd).1.2 s j j' sj sj'
      obtain rfl := (fn0_function_l K idx.fst).1.2 s i i' si si'
      exact h.elim (fun h' => fl.1.2 _ _ _ jy h'.2) (fun h' => (h'.1 eq).elim)
    · obtain ⟨y,yu,jy⟩ := fn.2.2 j jw
      refine ⟨y,yu,⟨i,iw,j,jw,si,sj,.inr ⟨eq,jy⟩⟩,?_⟩
      rintro y' ⟨i',_,j',_,si',sj',h⟩
      obtain rfl := (fn0_function_l K idx.snd).1.2 s j j' sj sj'
      obtain rfl := (fn0_function_l K idx.fst).1.2 s i i' si si'
      exact h.elim (fun h' => (eq h'.1).elim) (fun h' => fn.1.2 _ _ _ jy h'.2)
  refine ⟨T,tf,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨s,sy⟩
    obtain ⟨_,i,_,j,_,_,_,h|h⟩ := (rows s y).mp sy
    · exact .inl ⟨j,h.2⟩
    · exact .inr ⟨j,h.2⟩
  · have ord := hw.isOrdinal K
    rintro (⟨j,jy⟩|⟨j,jy⟩)
    · have jw := fl.input_mem_of_pairMember jy
      obtain ⟨s,pr⟩ := oc_pair_exists_l J Z (ord.mem zw) (ord.mem jw)
      obtain ⟨si,sj⟩ := (idx.read s z j).mpr ⟨zw,jw,pr⟩
      exact ⟨s,(rows s y).mpr ⟨oc_pair_natural_l J Z hw zw jw pr,z,zw,j,jw,si,sj,.inl ⟨rfl,jy⟩⟩⟩
    · have jw := fn.input_mem_of_pairMember jy
      obtain ⟨s,pr⟩ := oc_pair_exists_l J Z (ord.mem ow) (ord.mem jw)
      obtain ⟨si,sj⟩ := (idx.read s o j).mpr ⟨ow,jw,pr⟩
      exact ⟨s,(rows s y).mpr ⟨oc_pair_natural_l J Z hw ow jw pr,o,ow,j,jw,si,sj,.inr ⟨zo,jy⟩⟩⟩

def TypedTask (C R G : M.Domain) : Prop :=
  ∀ B, M.IsCartesianProduct J B C R → M.IsSetFunctionFromTo J G B C

/-- Simultaneously route the entire nonempty finite witness list on
every genuine scheduled cell. Outputs the actual set function used
in dc_chart_sequence and moving_cell_agreement, not two unrelated
lists or separate choices in V. -/
theorem finite_task_menu {w f g z o U R Cs : M.Domain}
    (hw : M.IsOmega w) (zw : M.mem z w) (ow : M.mem o w) (zo : o≠z)
    (idx : Kc_index_d J w f g) (dc : Dc_d J w) (cs : M.IsSetFunctionFromTo J Cs w U)
    (Φ : Lr_family) (ne : Φ ≠ [])
    (witness : ∀ q ∈ Φ, ∀ i, M.mem i w → ∀ C, Rd_entry_d i C Cs →
      ∃ nc : Nonempty {x // M.mem x C}, M.TransitiveSet C ∧ Rd_closed_d C ∧
        ∃ G, M.mem G U ∧ TypedTask Z C R G ∧ Responds (R := R) nc q.2 G) :
    ∃ T, M.IsSetFunctionFromTo J T w U ∧
      (∀ i G, Rd_entry_d i G T → ∃ C, M.mem C U ∧ TypedTask Z C R G) ∧
      ∀ i C, Rd_entry_d i C Cs → ∀ nc : Nonempty {x // M.mem x C}, ∀ q ∈ Φ,
        ∃ G, Recurrent w T G ∧ Responds (R := R) nc q.2 G := by
  have menu : ∃ L, M.IsSetFunctionFromTo J L w U ∧
      (∀ G, Hit L G → ∃ C, M.mem C U ∧ TypedTask Z C R G) ∧
      ∀ i C, Rd_entry_d i C Cs → ∀ nc : Nonempty {x // M.mem x C}, ∀ q ∈ Φ,
        ∃ G, Hit L G ∧ Responds (R := R) nc q.2 G := by
    induction Φ with
    | nil => exact (ne rfl).elim
    | cons q Φ ih =>
      obtain ⟨A,af,role⟩ := select_responses Z q.2 hw dc cs (witness q (by simp))
      have localTyped G (ag : Hit A G) : ∃ C, M.mem C U ∧ TypedTask Z C R G := by
        obtain ⟨i,ig⟩ := ag
        obtain ⟨C,cu,ic⟩ := cs.2.2 i (af.input_mem_of_pairMember ig)
        exact ⟨C,cu,(role i C G ic ig).1⟩
      have localFirst i C (ic : Rd_entry_d i C Cs) (nc : Nonempty {x // M.mem x C}) :
          ∃ G, Hit A G ∧ Responds (R := R) nc q.2 G := by
        obtain ⟨G,_,ig⟩ := af.2.2 i (cs.input_mem_of_pairMember ic)
        exact ⟨G,⟨i,ig⟩,(role i C G ic ig).2 nc⟩
      by_cases nil : Φ = []
      · subst Φ
        exact ⟨A,af,localTyped,fun i C ic nc q' h => (List.mem_singleton.mp h) ▸ localFirst i C ic nc⟩
      obtain ⟨B,bf,scop,sub⟩ := ih nil (fun r h => witness r (List.mem_cons_of_mem _ h))
      obtain ⟨L,lf,hits⟩ := interleave Z hw zw ow zo idx af bf
      refine ⟨L,lf,fun G h => ((hits G).mp h).elim (localTyped G) (scop G),?_⟩
      intro i C ic nc r hr
      rcases List.mem_cons.mp hr with h|h
      · subst r; obtain ⟨G,hg,ans⟩ := localFirst i C ic nc
        exact ⟨G,(hits G).mpr (.inl hg),ans⟩
      obtain ⟨G,hg,ans⟩ := sub i C ic nc r h
      exact ⟨G,(hits G).mpr (.inr hg),ans⟩
  obtain ⟨L,lf,scop,hit⟩ := menu
  obtain ⟨T,tf,rec,raw⟩ := fair_schedule Z hw idx lf
  refine ⟨T,tf,fun i G ig => ?_,?_⟩
  · obtain ⟨a,_,ag⟩ := raw i G ig
    exact scop G ⟨a,ag⟩
  · intro i C ic nc q hq
    obtain ⟨G,⟨j,jg⟩,ans⟩ := hit i C ic nc q hq
    exact ⟨G,rec j G jg,ans⟩
#print axioms interleave
#print axioms finite_task_menu
end UltimateL.RouteA
