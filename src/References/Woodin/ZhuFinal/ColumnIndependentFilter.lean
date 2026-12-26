import ColumnUltrafilterValid
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate SideSubset / sideSubset_m (X PiMap a y) in M :=
  ⟪(∀ x ∈ X,rd_entry0_sat_l(y,x,PiMap) → x ∈ a) ∨
    (∀ x ∈ X,¬ rd_entry0_sat_l(y,x,PiMap) → x ∈ a)⟫

set_predicate ManySides / manySides_m (w X R PiMap a) in M using Z, Z.1,J :=
  ⟪∃ E,(∀ y,y ∈ E ↔ y ∈ R ∧ SideSubset(X,PiMap,a,y)) ∧ ¬ finite_sat_l(w,E)⟫

set_predicate PatternCover / patternCover_m (w X R PiMap A Pos Neg) in M using Z, Z.1,J :=
  ⟪Pos ⊆ R ∧ Neg ⊆ R ∧ finite_sat_l(w,Pos) ∧ finite_sat_l(w,Neg) ∧
    (∀ y ∈ Pos,y ∉ Neg) ∧
    (∀ x ∈ X, (∀ y ∈ Pos,rd_entry0_sat_l(y,x,PiMap)) →
      (∀ y ∈ Neg,¬ rd_entry0_sat_l(y,x,PiMap)) → ∀ a ∈ A,x ∈ a)⟫

set_predicate FiniteMeetCover / finiteMeetCover_m (w X S a) in M using Z,Z.1,J :=
  ⟪∃ A,A ⊆ S ∧ finite_sat_l(w,A) ∧ (∀ x ∈ X,(∀ b ∈ A,x ∈ b) → x ∈ a)⟫

set_predicate PatternInd / patternInd_m (w X R PiMap S A) in M using Z,Z.1,J :=
  ⟪A ⊆ S → ∃ P N,PatternCover(w,X,R,PiMap,A,P,N)⟫

include Z in
theorem many_side_patterns {w X R PiMap S A : M.Domain} (hw : M.IsOmega w)
    (many : ∀ a,M.mem a S → ManySides Z w X R PiMap a)
    (finite : Finite_d J w A) (sub : M.MemberSubset A S) :
    ∃ P N,PatternCover Z w X R PiMap A P N := by
  let ρ : Env M 5 := ⟨fun i=>[S,PiMap,R,X,w].get i,fun _=>w⟩
  let φ : UnarySchema 5 := ⟨closedₛ patternInd_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  have sat A : φ.denote ρ A ↔ M.MemberSubset A S → ∃ P N,PatternCover Z w X R PiMap A P N := by
    exact patternInd_sat_l Z ((ρ.push A)) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply (sat A).mp (ZF.finite_ind_l J Z hw φ ρ ?_ ?_ A finite) sub
  · intro B be
    exact (sat B).mpr (fun _=>⟨B,B,fun y hy=>(be y hy).elim,fun y hy=>(be y hy).elim,
      ZF.finite_empty_l J Z hw be,ZF.finite_empty_l J Z hw be,fun y hy=>(be y hy).elim,
      fun x xx hp hn a aa=>(be a aa).elim⟩)
  · intro B a C _ ih ins
    apply (sat C).mpr
    intro cs
    have bs : M.MemberSubset B S := fun z zb=>cs z ((ins z).mpr (.inl zb))
    have aS := cs a ((ins a).mpr (.inr rfl))
    obtain ⟨P,N,pr,nr,pf,nf,disj,valid⟩ := (sat B).mp ih bs
    obtain ⟨E,er,ne⟩ := many a aS
    obtainₛ V,vr := ⟪y ∈ R | y ∈ P ∨ y ∈ N⟫
    have vf : Finite_d J w V := ZF.finite_union_l J Z hw pf nf (fun x=>(vr x).trans ⟨And.right,fun h=>⟨h.elim (pr x) (nr x),h⟩⟩)
    obtain ⟨y,ye,ynv⟩ : ∃ y,M.mem y E ∧ ¬M.mem y V := by
      apply Classical.byContradiction
      intro no
      exact ne (ZF.finite_subset_l J Z vf (fun y ye=>Classical.byContradiction fun yn=>no ⟨y,ye,yn⟩))
    obtain ⟨yr,side⟩ := (er y).mp ye
    have ynp : ¬ M.mem y P := fun yp=>ynv ((vr y).mpr ⟨yr,.inl yp⟩)
    have ynn : ¬ M.mem y N := fun yn=>ynv ((vr y).mpr ⟨yr,.inr yn⟩)
    rcases side with positive|negative
    · obtainₛ P',p'r := ⟪z ∈ R | z ∈ P ∨ GhEqual(z,y)⟫
      have ins' z := (p'r z).trans ⟨And.right,fun h=>⟨h.elim (pr z) (fun eq=>eq.symm ▸ yr),h⟩⟩
      have pf' := ZF.finite_insert_l J Z hw pf ins'
      refine ⟨P',N,fun z zp=>((p'r z).mp zp).1,nr,pf',nf,?_,?_⟩
      · intro z zp zn
        exact ((ins' z).mp zp).elim (fun h=>disj z h zn) (fun eq=>ynn (eq ▸ zn))
      · intro x xx hp hn b bc
        rcases (ins b).mp bc with bb|rfl
        · exact valid x xx (fun z zp=>hp z ((ins' z).mpr (.inl zp))) hn b bb
        · exact positive x xx (hp y ((ins' y).mpr (.inr rfl)))
    · obtainₛ N',n'r := ⟪z ∈ R | z ∈ N ∨ GhEqual(z,y)⟫
      have ins' z := (n'r z).trans ⟨And.right,fun h=>⟨h.elim (nr z) (fun eq=>eq.symm ▸ yr),h⟩⟩
      have nf' := ZF.finite_insert_l J Z hw nf ins'
      refine ⟨P,N',pr,fun z zn=>((n'r z).mp zn).1,pf,nf',?_,?_⟩
      · intro z zp zn
        exact ((ins' z).mp zn).elim (fun h=>disj z zp h) (fun eq=>ynp (eq ▸ zp))
      · intro x xx hp hn b bc
        rcases (ins b).mp bc with bb|rfl
        · exact valid x xx hp (fun z zn=>hn z ((ins' z).mpr (.inl zn))) b bb
        · exact negative x xx (hn y ((ins' y).mpr (.inr rfl)))


theorem independent_family_ultrafilter (AC : M.Models ZFC)
    {w X R PiMap : M.Domain} (hw : M.IsOmega w)
    (independent : ∀ P N,M.MemberSubset P R → M.MemberSubset N R →
      Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AC))) w P →
      Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AC))) w N →
      (∀ y,M.mem y P → ¬ M.mem y N) →
      ∃ x,M.mem x X ∧ (∀ y,M.mem y P → Rd_entry_d y x PiMap) ∧
        (∀ y,M.mem y N → ¬ Rd_entry_d y x PiMap)) :
    ∃ U,Maximal_d X U ∧ ∀ a,M.mem a U →
      ∃ E,Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AC))) w E ∧
        ∀ y,M.mem y E ↔ M.mem y R ∧
          ((∀ x,M.mem x a → Rd_entry_d y x PiMap) ∨ (∀ x,M.mem x a → ¬ Rd_entry_d y x PiMap)) := by
  let Z := ZFC.models_zf_l AC
  let J := kp_pair_l (ZF.modelsKP Z)
  let K := ZF.modelsKP Z
  obtainₛ Y,pow := ⟪𝒫(X)⟫
  obtainₛ S,sr := ⟪a ∈ Y | ManySides(w,X,R,PiMap,a)⟫ using J
  obtainₛ F,fr := ⟪a ∈ Y | FiniteMeetCover(w,X,S,a)⟫ using J
  have F₀ : IsFilter_d X F := by
    refine ⟨fun a af=>(pow a).mp ((fr a).mp af).1,?_,?_,?_⟩
    · obtain ⟨o,oe,ow⟩ := hw.1.1
      exact (fr X).mpr ⟨(pow X).mpr (fun _ h=>h),o,fun y oy=>(oe y oy).elim,ZF.finite_empty_l J Z hw oe,
        fun x xx _=>xx⟩
    · intro a b af ab bx
      obtain ⟨_,A,as,finite,cov⟩ := (fr a).mp af
      exact (fr b).mpr ⟨(pow b).mpr bx,A,as,finite,fun x xx h=>ab x (cov x xx h)⟩
    · intro a b af bf
      obtain ⟨_,A,as,fa,ca⟩ := (fr a).mp af
      obtain ⟨_,B,bs,fb,cb⟩ := (fr b).mp bf
      obtainₛ C,cr := ⟪t ∈ S | t ∈ A ∨ t ∈ B⟫
      have cr' t := (cr t).trans ⟨And.right,fun h=>⟨h.elim (as t) (bs t),h⟩⟩
      have fc := ZF.finite_union_l J Z hw fa fb cr'
      obtainₛ D,dr := ⟪x ∈ X | x ∈ a ∧ x ∈ b⟫
      refine ⟨D,(fr D).mpr ⟨(pow D).mpr (fun x xd=>((dr x).mp xd).1),C,fun t tc=>((cr t).mp tc).1,fc,?_⟩,
        fun x xd=>((dr x).mp xd).2.1,fun x xd=>((dr x).mp xd).2.2⟩
      intro x xx h
      exact (dr x).mpr ⟨xx,ca x xx (fun t ta=>h t ((cr' t).mpr (.inl ta))),
        cb x xx (fun t tb=>h t ((cr' t).mpr (.inr tb)))⟩
  have proper : Proper_d F := by
    intro a af
    obtain ⟨_,B,bs,fb,cov⟩ := (fr a).mp af
    obtain ⟨P,N,pr,nr,pf,nf,disj,valid⟩ := many_side_patterns Z hw (fun a aS=>((sr a).mp aS).2) fb bs
    obtain ⟨x,xx,hp,hn⟩ := independent P N pr nr pf nf disj
    exact ⟨x,cov x xx (valid x xx hp hn)⟩
  obtain ⟨U,ult,fu⟩ := internal_ultrafilter_extension AC ⟨F₀,proper⟩
  refine ⟨U,ult,?_⟩
  intro a au
  obtainₛ E,er := ⟪y ∈ R | (∀ x ∈ a,rd_entry0_sat_l(y,x,PiMap)) ∨
    (∀ x ∈ a,¬ rd_entry0_sat_l(y,x,PiMap))⟫
  refine ⟨E,?_,er⟩
  apply Classical.byContradiction
  intro ne
  obtainₛ C,cr := ⟪x ∈ X | x ∉ a⟫
  have CY := (pow C).mpr (fun x xc=>((cr x).mp xc).1)
  have read y : M.mem y E ↔ M.mem y R ∧ SideSubset (M:=M) X PiMap C y := by
    refine (er y).trans (and_congr Iff.rfl ⟨?_,?_⟩)
    · intro h
      exact h.elim
        (fun ax=>.inr (fun x xx no=>(cr x).mpr ⟨xx,fun xa=>no (ax x xa)⟩))
        (fun ax=>.inl (fun x xx yes=>(cr x).mpr ⟨xx,fun xa=>ax x xa yes⟩))
    · intro h
      exact h.elim
        (fun cx=>.inr (fun x xa yes=>((cr x).mp (cx x (ult.1.1 a au x xa) yes)).2 xa))
        (fun cx=>.inl (fun x xa=>Classical.byContradiction fun no=>((cr x).mp (cx x (ult.1.1 a au x xa) no)).2 xa))
  have cS := (sr C).mpr ⟨CY,E,read,ne⟩
  obtain ⟨B,bB⟩ := KP.exists_singleton K C
  obtain ⟨o,oe,ow⟩ := hw.1.1
  have fb := ZF.finite_insert_l J Z hw (ZF.finite_empty_l J Z hw oe) (fun x=>(bB x).trans ⟨Or.inr,fun h=>h.elim (fun hx=>(oe x hx).elim) id⟩)
  have fs : M.mem C F := (fr C).mpr ⟨CY,B,fun t tb=> ((bB t).mp tb) ▸ cS,
    fb,fun x xx h=>h C ((bB C).mpr rfl)⟩
  obtain ⟨V,vu,va,vc⟩ := ult.1.2.2.2 a C au (fu C fs)
  obtain ⟨x,xv⟩ := ult.2.1 V vu
  exact ((cr x).mp (vc x xv)).2 (va x xv)
#print axioms independent_family_ultrafilter
#print axioms many_side_patterns
end UltimateL.RouteCol
