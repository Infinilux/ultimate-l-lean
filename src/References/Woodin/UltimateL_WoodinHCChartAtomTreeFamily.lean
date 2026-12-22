import UltimateL_WoodinHCPackedPairTree

/-! Generate the *actual* table consumed by the chart-atoms
conjunction. Its sign for (i,j) is literally H(i) ∈ H(j), not an
inferred sign of an incompletely read input chart. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhChartAtomFixedRow / ghChartAtomFixedRow_m
    (w P Q G G' H T₀ T₁ f g d k U) in M using I, Z.1 :=
  ⟪∃ i j x y V T, rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g) ∧
    rd_entry0_sat_l(i,x,H) ∧ rd_entry0_sat_l(j,y,H) ∧
    ((¬ x ∈ y ∧ T = T₀) ∨ (x ∈ y ∧ T = T₁)) ∧
    (∀ q, q ∈ V ↔ q ∈ G ∧ GhPCWord(f,g,i,j,q) ∧
      ∃ n ∈ w, Formula.satisfies_isFunctionFromTo_iff(q,n,Q) ∧
        ∃ t ∈ T, Formula.satisfies_isRightFunctionProjection_iff(t,q,n,P)) ∧
    (∀ q, q ∈ U ↔ q ∈ G' ∧ ∃ t ∈ V, fseq_recode_sat_l(d,q,t))⟫

/-- With one common actual letter rechart, form the exact omega
sequence of signed chart atom trees. Its uniqueness is from the
literal node equations, not from an indexed choice axiom. -/
theorem gh_chart_atom_tree_family {w P Q Q' F G G' H A T₀ T₁ f g d : M.Domain}
    (prod : M.IsCartesianProduct I Q w P)
    (fs : Fseq_space_d I w P F) (gs : Fseq_space_d I w Q G) (gs' : Fseq_space_d I w Q' G')
    (t₀ : Tree_d (M := M) F T₀) (t₁ : Tree_d (M := M) F T₁)
    (idx : Kc_index_d I w f g) (hf : M.IsSetFunctionFromTo I H w A)
    (df : M.IsSetFunctionFromTo I d Q' Q) :
    ∃ X D, M.IsPowerSetOf X G' ∧ M.IsSetFunctionFromTo I D w X ∧
      ∀ k U, Rd_entry_d k U D ↔ M.mem k w ∧ GhChartAtomFixedRow Z w P Q G G' H T₀ T₁ f g d k U := by
  obtain ⟨X,power⟩ := ZF.exists_powerSet Z G'
  have formula (k U : M.Domain) :
      GhChartAtomFixedRow Z w P Q G G' H T₀ T₁ f g d k U ↔
      ∃ i j x y V T, Rd_entry_d k i f ∧ Rd_entry_d k j g ∧
        Rd_entry_d i x H ∧ Rd_entry_d j y H ∧
        ((¬ M.mem x y ∧ T = T₀) ∨ (M.mem x y ∧ T = T₁)) ∧
        GhPCTree Z w P Q G T f g i j V ∧ Tr_pull_d I d G' V U := by
    constructor
    · rintro ⟨i,j,x,y,V,T,ki,kj,ix,jy,sign,read,pull⟩
      have sign' : (¬ M.mem x y ∧ T = T₀) ∨ (M.mem x y ∧ T = T₁) :=
        sign.elim (fun h => .inl ⟨h.1,Z.1.eq_of_same_members T T₀ h.2⟩)
          (fun h => .inr ⟨h.1,Z.1.eq_of_same_members T T₁ h.2⟩)
      exact ⟨i,j,x,y,V,T,ki,kj,ix,jy,sign',read,pull⟩
    · rintro ⟨i,j,x,y,V,T,ki,kj,ix,jy,sign,read,pull⟩
      refine ⟨i,j,x,y,V,T,ki,kj,ix,jy,?_,read,pull⟩
      rcases sign with ⟨h,rfl⟩ | ⟨h,rfl⟩
      · exact .inl ⟨h,fun _ => Iff.rfl⟩
      · exact .inr ⟨h,fun _ => Iff.rfl⟩
  obtainₛ (point) D, fn, law := ⟪k ∈ w ↦ U ∈ X |
    ∃ i j x y V T, rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g) ∧
      rd_entry0_sat_l(i,x,H) ∧ rd_entry0_sat_l(j,y,H) ∧
      ((¬ x ∈ y ∧ T = T₀) ∨ (x ∈ y ∧ T = T₁)) ∧
      (∀ q, q ∈ V ↔ q ∈ G ∧ GhPCWord(f,g,i,j,q) ∧
        ∃ n ∈ w, Formula.satisfies_isFunctionFromTo_iff(q,n,Q) ∧
          ∃ t ∈ T, Formula.satisfies_isRightFunctionProjection_iff(t,q,n,P)) ∧
      (∀ q, q ∈ U ↔ q ∈ G' ∧ ∃ t ∈ V, fseq_recode_sat_l(d,q,t))⟫ using I
  case value =>
    intro k kw
    obtain ⟨i,iw,ki⟩ := idx.fst.2.1 k kw
    obtain ⟨j,jw,kj⟩ := idx.snd.2.1 k kw
    obtain ⟨x,_,ix⟩ := hf.2.2 i iw
    obtain ⟨y,_,jy⟩ := hf.2.2 j jw
    obtain ⟨T,tT,sign⟩ : ∃ T, Tree_d (M := M) F T ∧
        ((¬ M.mem x y ∧ T = T₀) ∨ (M.mem x y ∧ T = T₁)) := by
      by_cases xy : M.mem x y
      · exact ⟨T₁,t₁,.inr ⟨xy,rfl⟩⟩
      · exact ⟨T₀,t₀,.inl ⟨xy,rfl⟩⟩
    obtain ⟨V,vTree,vRead⟩ := gh_packed_pair_tree (f := f) (g := g) (i := i) (j := j) Z prod fs gs tT
    obtain ⟨U,pull⟩ := tr_pull_exists_l I Z d G' V
    have uTree := pull.tree_l I Z df gs' gs vTree
    refine ⟨U,(power U).mpr uTree.1,⟨i,j,x,y,V,T,ki,kj,ix,jy,sign,vRead,pull⟩,?_⟩
    rintro U' ⟨i',j',x',y',V',T',ki',kj',ix',jy',sign',vRead',pull'⟩
    have ei := (fn0_function_l K idx.fst).1.2 k i' i ki' ki
    have ej := (fn0_function_l K idx.snd).1.2 k j' j kj' kj
    subst i'; subst j'
    have ex := hf.1.2 i x' x ix' ix
    have ey := hf.1.2 j y' y jy' jy
    subst x'; subst y'
    have eT : T' = T := by
      rcases sign with ⟨notxy,h⟩ | ⟨xy,h⟩
      · rcases sign' with ⟨_,h'⟩ | ⟨bad,_⟩
        · exact h'.trans h.symm
        · exact (notxy bad).elim
      · rcases sign' with ⟨bad,_⟩ | ⟨_,h'⟩
        · exact (bad xy).elim
        · exact h'.trans h.symm
    subst T'
    have eqV : V' = V := Z.1.eq_of_same_members V' V
      (fun q => (vRead' q).trans (vRead q).symm)
    subst V'
    exact Z.1.eq_of_same_members U U' (fun q => (pull q).trans (pull' q).symm)
  exact ⟨X,D,power,fn,fun k U => (law k U).trans (and_congr_right (fun _ => (formula k U).symm))⟩

#print axioms gh_chart_atom_tree_family


set_predicate GhChartAtomTable / ghChartAtomTable_m
    (w P Q G G' H T₀ T₁ f g d D) in M using I, Z.1 :=
  ⟪Formula.satisfies_isRelation_iff(D) ∧ (∀ k U, rd_entry0_sat_l(k,U,D) ↔ k ∈ w ∧
    ∃ i j x y V T, rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g) ∧
      rd_entry0_sat_l(i,x,H) ∧ rd_entry0_sat_l(j,y,H) ∧
      ((¬ x ∈ y ∧ T = T₀) ∨ (x ∈ y ∧ T = T₁)) ∧
      (∀ q, q ∈ V ↔ q ∈ G ∧ GhPCWord(f,g,i,j,q) ∧
        ∃ n ∈ w, Formula.satisfies_isFunctionFromTo_iff(q,n,Q) ∧
          ∃ t ∈ T, Formula.satisfies_isRightFunctionProjection_iff(t,q,n,P)) ∧
      (∀ q, q ∈ U ↔ q ∈ G' ∧ ∃ t ∈ V, fseq_recode_sat_l(d,q,t)))⟫

/-- The actual graph of signed atom trees, not merely each of its
individual rows, is OD when the fixed ground chart and rechart
parameters are OD. -/
theorem gh_chart_atom_table_od {w P Q G G' H T₀ T₁ f g d D : M.Domain}
    (hw : M.IsOmega w) (read : GhChartAtomTable Z w P Q G G' H T₀ T₁ f g d D)
    (op : Od_d (M := M) P) (oq : Od_d (M := M) Q) (oG : Od_d (M := M) G)
    (oG' : Od_d (M := M) G') (oh : Od_d (M := M) H)
    (ot₀ : Od_d (M := M) T₀) (ot₁ : Od_d (M := M) T₁)
    (of : Od_d (M := M) f) (og : Od_d (M := M) g) (od : Od_d (M := M) d) :
    Od_d (M := M) D := by
  let φ : UnarySchema 11 := ⟨closedₛ ghChartAtomTable_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10)
    (.bound 11) .newest⟩
  let ρ : Env M 11 := ⟨fun k => [w,P,Q,G,G',H,T₀,T₁,f,g,d].get k,fun _ => w⟩
  have all : ∀ k, Ob_d (M := M) w (ρ.bound k) :=
    Fin.cases (ob_parameter_l Z w) (Fin.cases (ob_of_od_l Z w op)
      (Fin.cases (ob_of_od_l Z w oq) (Fin.cases (ob_of_od_l Z w oG)
        (Fin.cases (ob_of_od_l Z w oG') (Fin.cases (ob_of_od_l Z w oh)
          (Fin.cases (ob_of_od_l Z w ot₀) (Fin.cases (ob_of_od_l Z w ot₁)
            (Fin.cases (ob_of_od_l Z w of) (Fin.cases (ob_of_od_l Z w og)
              (Fin.cases (ob_of_od_l Z w od) (fun k => k.elim0)))))))))))
  apply (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
  refine ob_closed_l Z w φ ρ all ?_
  intro U
  have truth : φ.denote ρ U ↔ GhChartAtomTable Z w P Q G G' H T₀ T₁ f g d U := by
    simp only [φ,schema_read,ghChartAtomTable_sat_l Z]
    rfl
  exact truth.trans ⟨fun h => h.1.eq_of_pairMember_iff Z.1 read.1
    (fun a b => (h.2 a b).trans (read.2 a b).symm),fun eq => eq.symm ▸ read⟩

#print axioms gh_chart_atom_table_od


/-- Obtain the actual OD table of both signed E tree pullbacks,
with the prescribed sign at each chart atom and one uniform
rechart already fixed in HOD. -/
theorem gh_chart_atom_od_tree_family {w P Q Q' F G G' H A T₀ T₁ f g d : M.Domain}
    (hw : M.IsOmega w) (prod : M.IsCartesianProduct I Q w P)
    (fs : Fseq_space_d I w P F) (gs : Fseq_space_d I w Q G) (gs' : Fseq_space_d I w Q' G')
    (t₀ : Tree_d (M := M) F T₀) (t₁ : Tree_d (M := M) F T₁)
    (idx : Kc_index_d I w f g) (hf : M.IsSetFunctionFromTo I H w A)
    (df : M.IsSetFunctionFromTo I d Q' Q)
    (op : Od_d (M := M) P) (oq : Od_d (M := M) Q) (oG : Od_d (M := M) G)
    (oG' : Od_d (M := M) G') (oh : Od_d (M := M) H)
    (ot₀ : Od_d (M := M) T₀) (ot₁ : Od_d (M := M) T₁)
    (of : Od_d (M := M) f) (og : Od_d (M := M) g) (od : Od_d (M := M) d) :
    ∃ X D, M.IsPowerSetOf X G' ∧ M.IsSetFunctionFromTo I D w X ∧
      Od_d (M := M) D ∧ GhChartAtomTable Z w P Q G G' H T₀ T₁ f g d D := by
  obtain ⟨X,D,power,fn,law⟩ := gh_chart_atom_tree_family Z prod fs gs gs' t₀ t₁ idx hf df
  have read : GhChartAtomTable Z w P Q G G' H T₀ T₁ f g d D := ⟨fn.1.1,law⟩
  exact ⟨X,D,power,fn,gh_chart_atom_table_od Z hw read op oq oG oG' oh ot₀ ot₁ of og od,read⟩

#print axioms gh_chart_atom_od_tree_family

end UltimateL.Intro.RankMarker
