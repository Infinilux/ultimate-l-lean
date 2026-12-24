import UltimateL_WoodinGHNormProperMicroDescent

/-! Preserve an actual source function and *all* its real sections
simultaneously, not just the displayed positive cell. The only
remaining missing decoder assertion is that a suitable ordinal tag
in the earlier full level defines the transported function. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1300000

set_predicate GhNormRowCell / ghNormRowCell_m (T F r z) in M :=
  ⟪∃ y ∈ T, rd_entry0_sat_l(r,y,F) ∧ z ∈ y⟫

set_predicate GhNormRowFunction / ghNormRowFunction_m (T F) in M using Z.1 :=
  ⟪(∀ p ∈ F, ∃ r ∈ T, ∃ y ∈ T, kpair0_sat_l(p,r,y)) ∧
    ∀ r ∈ T, ∀ y ∈ T, ∀ z ∈ T, rd_entry0_sat_l(r,y,F) → rd_entry0_sat_l(r,z,F) →
      Formula.satisfies_extensionalEq_iff_eq(y,z)⟫

theorem gh_norm_row_function_exact {T F : M.Domain} (tr : M.TransitiveSet T) (ft : M.mem F T) :
    GhNormRowFunction (M:=M) T F ↔ M.IsSetFunction J F := by
  constructor
  · rintro ⟨rel,single⟩
    refine ⟨fun p pf=>?_,fun r y z ry rz=>?_⟩
    · obtain ⟨r,_,y,_,pc⟩ := rel p pf
      exact ⟨r,y,pc⟩
    · obtain ⟨rt,yt⟩ := rd_entry_transitive_l tr ft ry
      exact single r rt y yt z (rd_entry_transitive_l tr ft rz).2 ry rz
  · rintro ⟨rel,single⟩
    refine ⟨fun p pf=>?_,fun r _ y _ z _=>single r y z⟩
    obtain ⟨r,y,pc⟩ := rel p pf
    have fields := pc.mem_l M tr (tr F ft p pf)
    exact ⟨r,fields.1,y,fields.2,pc⟩

theorem gh_norm_row_cell_exact {T F r z : M.Domain} (tr : M.TransitiveSet T) (ft : M.mem F T) :
    GhNormRowCell (M:=M) T F r z ↔ ∃ y, Rd_entry_d r y F ∧ M.mem z y :=
  ⟨fun ⟨y,_,ry,zy⟩=>⟨y,ry,zy⟩,fun ⟨y,ry,zy⟩=>⟨y,(rd_entry_transitive_l tr ft ry).2,ry,zy⟩⟩

noncomputable def ghNormRowBlock : Formula 1 5 :=
  .conj (ghNormRowFunction_m (.bound 0) (.bound 1)) (.conj (KP.ord0_m (.bound 2))
    (ghNormRowCell_m (.bound 0) (.bound 1) (.bound 3) (.bound 4)))

-- Using one implication rather than a conjunction preserves negative rows too.
noncomputable def ghNormRowQuery : Formula 1 5 :=
  .imp (.conj (ghNormRowFunction_m (.bound 0) (.bound 1)) (KP.ord0_m (.bound 2)))
    (ghNormRowCell_m (.bound 0) (.bound 1) (.bound 3) (.bound 4))
noncomputable def ghNormMapQuery : Formula 1 3 :=
  .conj (ghNormRowFunction_m (.bound 0) (.bound 1)) (KP.ord0_m (.bound 2))
private theorem fn_delta {n} (T F : Term n) : (ghNormRowFunction_m T F).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))) (.forallMem _ (.forallMem _
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.atom ..))))))
private theorem map_closed : ghNormMapQuery.FreeClosed :=
  ⟨ghNormRowFunction_m_freeClosed _ _ rfl rfl,KP.ord0_m_freeClosed _ rfl⟩
private theorem row_closed : ghNormRowQuery.FreeClosed :=
  ⟨⟨ghNormRowFunction_m_freeClosed _ _ rfl rfl,KP.ord0_m_freeClosed _ rfl⟩,ghNormRowCell_m_freeClosed _ _ _ _ rfl rfl rfl rfl⟩
noncomputable def ghNormRowQueries : Lr_family := ghPureQueries ghNormMapQuery map_closed ++ ghPureQueries ghNormRowQuery row_closed

theorem gh_norm_copied_row {R S U A H G C F X X' L L' t t' : M.Domain} {extra : List M.Domain} {Φ : Lr_family}
    (fr : GhNormRealFragment Z R S U A H G extra Φ) (ta : M.TransitiveSet A) (co : GhNormFragmentCopy (M:=M) S H C F)
    (inc : ∀ q∈ghNormRowQueries,q∈Φ) (ts : M.TransitiveSet S) (rs : M.mem R S)
    (tx : M.TransitiveSet X) (tx' : M.TransitiveSet X') (lx : M.mem L X)
    (old : M.IsSetFunction J L) (ord : M.IsOrdinal t) (xx : Rd_entry_d X X' F) (ll : Rd_entry_d L L' F)
    (tt : Rd_entry_d t t' F) :
    M.IsSetFunction J L' ∧ M.IsOrdinal t' ∧ ∀ r z, M.mem r R → M.mem z R →
      ((∃ y,Rd_entry_d r y L ∧ M.mem z y) ↔ ∃ y,Rd_entry_d r y L' ∧ M.mem z y) := by
  have lx' := (co.copy.member L X L' X' ll xx).mp lx
  have mapread (v : Fin 3→M.Domain) : Formula.satisfies ⟨v,fun _=>S⟩ ghNormMapQuery ↔
      GhNormRowFunction (M:=M) (v 0) (v 1) ∧ M.IsOrdinal (v 2) := by
    simp only [ghNormMapQuery,Formula.satisfies_conj_iff,ghNormRowFunction_sat_l Z,KP.ord0_sat_l K];rfl
  let a := fun i : Fin 3=>[X,L,t].get i
  let b := fun i : Fin 3=>[X',L',t'].get i
  have om := (gh_norm_row_function_exact Z tx lx).mpr old
  have nw := (mapread b).mp ((fr.transfer Z ta co ghNormMapQuery map_closed (.conj (fn_delta ..) (KP.ord0_delta_l ..))
    (fun q h=>inc q (List.mem_append_left _ h)) a b (Fin.cases xx (Fin.cases ll (Fin.cases tt (fun i=>i.elim0))))).mp
    ((mapread a).mpr ⟨om,ord⟩))
  refine ⟨(gh_norm_row_function_exact Z tx' lx').mp nw.1,nw.2,?_⟩
  intro r z rr zr
  let a' := fun j : Fin 5=>[X,L,t,r,z].get j
  let b' := fun j : Fin 5=>[X',L',t',r,z].get j
  have read (v : Fin 5→M.Domain) : Formula.satisfies ⟨v,fun _=>S⟩ ghNormRowQuery ↔
      ((GhNormRowFunction (M:=M) (v 0) (v 1) ∧ M.IsOrdinal (v 2)) → GhNormRowCell (M:=M) (v 0) (v 1) (v 3) (v 4)) := by
    simp only [ghNormRowQuery,Formula.satisfies_imp_iff,Formula.satisfies_conj_iff,ghNormRowFunction_sat_l Z,
      KP.ord0_sat_l K,ghNormRowCell_sat_l Z.1];rfl
  have all := (read a').symm.trans ((fr.transfer Z ta co ghNormRowQuery row_closed
    (.imp (.conj (fn_delta ..) (KP.ord0_delta_l ..)) (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))
    (fun q h=>inc q (List.mem_append_right _ h)) a' b' (Fin.cases xx (Fin.cases ll (Fin.cases tt
      (Fin.cases (co.fixes r (ts R rs r rr)) (Fin.cases (co.fixes z (ts R rs z zr)) (fun j=>j.elim0))))))).trans (read b'))
  have eq : GhNormRowCell (M:=M) X L r z ↔ GhNormRowCell (M:=M) X' L' r z :=
    ⟨fun h=>all.mp (fun _=>h) nw,fun h=>all.mpr (fun _=>h) ⟨om,ord⟩⟩
  exact gh_norm_row_cell_exact tx lx |>.symm.trans (eq.trans (gh_norm_row_cell_exact tx' lx'))

#print axioms gh_norm_copied_row
end UltimateL.Intro.RankMarker
