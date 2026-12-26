import UltimateL_WoodinHCNameQuery
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer
import YesMetaZFC.SetTheory.InnerModel.OD.Relations

/-! Exact fixed-real fibres for the actual `GhCodePair` of the atomic
Jensen-name query. Replacing the first real digit never changes the
ordinal witness in the same letter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhFibreLetter / ghFibreLetter_m (a f g i x y) in M :=
  ⟪∃ d k γ v, kpair0_sat_l(x,d,γ) ∧ kpair0_sat_l(y,k,γ) ∧
    rd_entry0_sat_l(i,v,a) ∧ rd_entry0_sat_l(k,v,f) ∧ rd_entry0_sat_l(k,d,g)⟫

set_predicate GhFibreWord / ghFibreWord_m (a f g n q t) in M :=
  ⟪∀ i ∈ n, ∀ x y, rd_entry0_sat_l(i,x,q) ∧ rd_entry0_sat_l(i,y,t) →
    GhFibreLetter(a,f,g,i,x,y)⟫

private theorem gh_read_mono {a b i v : M.Domain}
    (ab : M.MemberSubset a b) (rd : Rd_entry_d i v a) : Rd_entry_d i v b :=
  rd.elim fun p hp => ⟨p,hp.1,ab p hp.2⟩

include Z in
private theorem gh_fibre_letter_unique {w a f g i x y y' : M.Domain}
    (idx : Kc_index_d I w f g) (fa : Fn0_d w w a)
    (p : GhFibreLetter a f g i x y) (q : GhFibreLetter a f g i x y') :
    y = y' := by
  obtain ⟨d,k,γ,v,dx,ky,iv,kv,kd⟩ := p
  obtain ⟨d',k',γ',v',dx',ky',iv',kv',kd'⟩ := q
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M dx dx'
  obtain rfl : v = v' := (fn0_function_l K fa).1.2 i v v' iv iv'
  obtain rfl : k = k' := oc_pair_unique_l I Z
    ((idx.read k v d).mp ⟨kv,kd⟩).2.2 ((idx.read k' v d).mp ⟨kv',kd'⟩).2.2
  exact kpair_unique_l M Z.1 ky ky'

theorem gh_fibre_word_encode {w δ P a f g n q : M.Domain}
    (hw : M.IsOmega w) (prod : M.IsCartesianProduct I P w δ)
    (idx : Kc_index_d I w f g) (fa : Fn0_d w w a)
    (nw : M.MemberSubset n w) (fq : M.IsSetFunctionFromTo I q n P) :
    ∃ t, M.IsSetFunctionFromTo I t n P ∧ GhFibreWord a f g n q t := by
  have total i (in' : M.mem i n) : ∃ y, M.mem y P ∧
      ∃ x, Rd_entry_d i x q ∧ GhFibreLetter a f g i x y := by
    obtain ⟨x,xP,ix⟩ := fq.2.2 i in'
    obtain ⟨d,dw,γ,γδ,dx⟩ := (prod x).mp xP
    obtain ⟨v,vw,iv⟩ := fa.2.1 i (nw _ in')
    have ow := hw.isOrdinal K
    obtain ⟨k,code⟩ := oc_pair_exists_l I Z (ow.mem vw) (ow.mem dw)
    obtain ⟨kv,kd⟩ := (idx.read k v d).mpr ⟨vw,dw,code⟩
    obtain ⟨y,ky⟩ := I.total k γ
    exact ⟨y,(prod y).mpr ⟨k,(idx.fst.bound_l kv).1,γ,γδ,ky⟩,
      x,ix,d,k,γ,v,dx,ky,iv,kv,kd⟩
  obtainₛ (point) t, ft, law := ⟪i ∈ n ↦ y ∈ P |
    (y ∈ P ∧ ∃ x, rd_entry0_sat_l(i,x,q) ∧ GhFibreLetter(a,f,g,i,x,y))⟫ using I
  case unique =>
    intro i ni y y' p p'
    obtain ⟨_,x,ix,hy⟩ := p
    obtain ⟨_,x',ix',hy'⟩ := p'
    obtain rfl : x = x' := fq.1.2 i x x' ix ix'
    exact gh_fibre_letter_unique Z idx fa hy hy'
  refine ⟨t,ft,?_⟩
  rintro i ni x y ⟨ix,iy⟩
  obtain ⟨_,_,x',ix',hy⟩ := (law i y).mp iy
  have eq := fq.1.2 i x' x ix' ix
  exact eq ▸ hy

include Z in
private theorem gh_fibre_word_unique {w P a f g n q t t' : M.Domain}
    (idx : Kc_index_d I w f g) (fa : Fn0_d w w a)
    (fq : M.IsSetFunctionFromTo I q n P) (ft : M.IsSetFunctionFromTo I t n P)
    (ft' : M.IsSetFunctionFromTo I t' n P)
    (r : GhFibreWord a f g n q t) (s : GhFibreWord a f g n q t') : t = t' := by
  apply ft.1.1.eq_of_pairMember_iff Z.1 ft'.1.1
  intro i y
  constructor
  · intro iy
    have in' := ft.input_mem_of_pairMember iy
    obtain ⟨x,_,ix⟩ := fq.2.2 i in'
    obtain ⟨y',_,iy'⟩ := ft'.2.2 i in'
    exact (gh_fibre_letter_unique Z idx fa (r i in' x y ⟨ix,iy⟩)
      (s i in' x y' ⟨ix,iy'⟩)).symm ▸ iy'
  · intro iy'
    have in' := ft'.input_mem_of_pairMember iy'
    obtain ⟨x,_,ix⟩ := fq.2.2 i in'
    obtain ⟨y',_,iy⟩ := ft.2.2 i in'
    exact (gh_fibre_letter_unique Z idx fa (r i in' x y' ⟨ix,iy⟩)
      (s i in' x y ⟨ix,iy'⟩)) ▸ iy

private theorem gh_fibre_word_restrict {a f g n m q t q' t' : M.Domain}
    (sub : M.MemberSubset m n) (sq : M.MemberSubset q' q) (st : M.MemberSubset t' t)
    (h : GhFibreWord a f g n q t) : GhFibreWord a f g m q' t' :=
  fun i im x y p => h i (sub _ im) x y ⟨gh_read_mono sq p.1,gh_read_mono st p.2⟩

set_predicate GhFibreTree / ghFibreTree_m (a f g w P F T S) in M using I, Z.1 :=
  ⟪∀ q, q ∈ S ↔ q ∈ F ∧ ∃ n ∈ w, Formula.satisfies_isFunctionFromTo_iff(q,n,P) ∧
    ∃ t ∈ T, Formula.satisfies_isFunctionFromTo_iff(t,n,P) ∧ GhFibreWord(a,f,g,n,q,t)⟫

/-- Pull an actual ordinal-labelled tree back while fixing the first
real. The source and target words carry the same ordinal coordinates,
and all nodes are actual finite graphs in the ambient model. -/
theorem gh_fibre_tree {w a f g P F T : M.Domain}
    (fs : Fseq_space_d I w P F) (tree : Tree_d (M := M) F T) :
    ∃ S, Tree_d (M := M) F S ∧ GhFibreTree Z a f g w P F T S := by
  obtainₛ S, read := ⟪q ∈ F | ∃ n ∈ w, Formula.satisfies_isFunctionFromTo_iff(q,n,P) ∧
    ∃ t ∈ T, Formula.satisfies_isFunctionFromTo_iff(t,n,P) ∧ GhFibreWord(a,f,g,n,q,t)⟫ using I
  refine ⟨S,⟨fun q h => ((read q).mp h).1,?_⟩,read⟩
  intro q qs r rf sub
  obtain ⟨_,n,nw,fq,t,tt,ft,match'⟩ := (read q).mp qs
  obtain ⟨m,mw,fr⟩ := (fs r).mp rf
  have mn : M.MemberSubset m n := fun i im => by
    obtain ⟨d,_,id⟩ := fr.2.2 i im
    exact fq.input_mem_of_pairMember (gh_read_mono sub id)
  obtainₛ u, cut := ⟪t ↾ m⟫ using I
  have fu := cut.isSetFunctionFromTo ft mn
  have ut := (ds_restrict_iff_l I fu ft.1).mp cut
  exact (read r).mpr ⟨rf,m,mw,fr,u,tree.2 t tt u ((fs u).mpr ⟨m,mw,fu⟩) ut,fu,
    gh_fibre_word_restrict mn sub ut match'⟩

/-- There is no new branch in the pulled tree: for each length,
determinism of the old-word reconstruction identifies the very prefix
of the same full old branch. -/
theorem gh_fibre_branch {w a f g P F T S q t : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d I w P F)
    (idx : Kc_index_d I w f g) (fa : Fn0_d w w a)
    (qf : M.IsSetFunctionFromTo I q w P) (tf : M.IsSetFunctionFromTo I t w P)
    (read : GhFibreTree Z a f g w P F T S)
    (rel : GhFibreWord a f g w q t) :
    Branch_d (M := M) F S q ↔ Branch_d (M := M) F T t := by
  constructor
  · intro qb
    apply (tree_branch_l I Z hw fs tf).mpr
    intro n nw
    obtain ⟨p,pf,cut,_⟩ := ds_prefix_l I Z hw qf nw
    have pq := (ds_restrict_iff_l I pf qf.1).mp cut
    obtain ⟨_,m,mw,pf',u,ut,uf,rel'⟩ := (read p).mp (qb p ((fs p).mpr ⟨n,nw,pf⟩) pq)
    obtain rfl : m = n := pf'.2.1.eq Z.1 pf.2.1
    obtain ⟨r,rf,cut',_⟩ := ds_prefix_l I Z hw tf nw
    have rt := (ds_restrict_iff_l I rf tf.1).mp cut'
    have rel'' := gh_fibre_word_restrict ((hw.isOrdinal K).transitive.memberSubset nw) pq rt rel
    have eq := gh_fibre_word_unique Z idx fa pf uf rf rel' rel''
    exact ⟨r,eq ▸ ut,cut'⟩
  · intro tb
    apply (tree_branch_l I Z hw fs qf).mpr
    intro n nw
    obtain ⟨p,pf,cut,_⟩ := ds_prefix_l I Z hw qf nw
    obtain ⟨r,rt,cut'⟩ := (tree_branch_l I Z hw fs tf).mp tb n nw
    have sub := (hw.isOrdinal K).transitive.memberSubset nw
    have rf := cut'.isSetFunctionFromTo tf sub
    exact ⟨p,(read p).mpr ⟨(fs p).mpr ⟨n,nw,pf⟩,n,nw,pf,r,rt,rf,
      gh_fibre_word_restrict sub ((ds_restrict_iff_l I pf qf.1).mp cut)
        ((ds_restrict_iff_l I rf tf.1).mp cut') rel⟩,cut⟩

#print axioms gh_fibre_tree
#print axioms gh_fibre_branch

include Z in
private theorem gh_fibre_pair_zip {w δ P b s : M.Domain}
    (prod : M.IsCartesianProduct I P w δ)
    (fb : M.IsSetFunctionFromTo I b w w) (fs : M.IsSetFunctionFromTo I s w δ) :
    ∃ q, M.IsSetFunctionFromTo I q w P ∧
      M.IsLeftFunctionProjection I b q w w ∧ M.IsRightFunctionProjection I s q w δ := by
  obtainₛ (point) q, fq, law := ⟪i ∈ w ↦ y ∈ P |
    ∃ d ∈ w, ∃ γ ∈ δ, rd_entry0_sat_l(i,d,b) ∧ rd_entry0_sat_l(i,γ,s) ∧ kpair0_sat_l(y,d,γ)⟫ using I
  case value =>
    intro i iw
    obtain ⟨d,dw,id⟩ := fb.2.2 i iw
    obtain ⟨γ,γδ,iγ⟩ := fs.2.2 i iw
    obtain ⟨y,dy⟩ := I.total d γ
    refine ⟨y,(prod y).mpr ⟨d,dw,γ,γδ,dy⟩,⟨d,dw,γ,γδ,id,iγ,dy⟩,?_⟩
    rintro x ⟨d',_,γ',_,id',iγ',dy'⟩
    obtain rfl : d = d' := fb.1.2 i d d' id id'
    obtain rfl : γ = γ' := fs.1.2 i γ γ' iγ iγ'
    exact kpair_unique_l M Z.1 dy dy'
  refine ⟨q,fq,⟨fb,?_⟩,⟨fs,?_⟩⟩
  · intro i d
    constructor
    · intro id
      obtain ⟨γ,γδ,iγ⟩ := fs.2.2 i (fb.input_mem_of_pairMember id)
      obtain ⟨y,dy⟩ := I.total d γ
      exact ⟨y,γ,(law i y).mpr ⟨fb.input_mem_of_pairMember id,d,fb.output_mem_of_pairMember id,γ,γδ,id,iγ,dy⟩,dy⟩
    · rintro ⟨y,γ,iy,dy⟩
      obtain ⟨_,d',_,γ',_,id',_,dy'⟩ := (law i y).mp iy
      exact (kpair_injective_l M dy' dy).1 ▸ id'
  · intro i γ
    constructor
    · intro iγ
      obtain ⟨d,dw,id⟩ := fb.2.2 i (fs.input_mem_of_pairMember iγ)
      obtain ⟨y,dy⟩ := I.total d γ
      exact ⟨y,d,(law i y).mpr ⟨fs.input_mem_of_pairMember iγ,d,dw,γ,fs.output_mem_of_pairMember iγ,id,iγ,dy⟩,dy⟩
    · rintro ⟨y,d,iy,dy⟩
      obtain ⟨_,d',_,γ',_,_,iγ',dy'⟩ := (law i y).mp iy
      exact (kpair_injective_l M dy' dy).2 ▸ iγ'

include Z in
private theorem gh_fibre_match_pair {w P a f g b c q t : M.Domain}
    (fa : Fn0_d w w a) (fq : M.IsSetFunctionFromTo I q w P)
    (ft : M.IsSetFunctionFromTo I t w P)
    (qb : M.IsLeftFunctionProjection I b q w w) (tc : M.IsLeftFunctionProjection I c t w w)
    (rel : GhFibreWord a f g w q t) : GhCodePair w f g a b c := by
  refine ⟨fn0_of_function_l K tc.1,?_⟩
  intro i iw v vw d dw k kw iv id ik
  obtain ⟨x,_,ix⟩ := fq.2.2 i iw
  obtain ⟨y,_,iy⟩ := ft.2.2 i iw
  obtain ⟨d',k',γ,v',dx,ky,iv',kv,kd⟩ := rel i iw x y ⟨ix,iy⟩
  obtain rfl : d = d' := qb.1.1.2 i d d' id ((qb.2 i d').mpr ⟨x,γ,ix,dx⟩)
  obtain rfl : k = k' := tc.1.1.2 i k k' ik ((tc.2 i k').mpr ⟨y,γ,iy,ky⟩)
  obtain rfl : v = v' := (fn0_function_l K fa).1.2 i v v' iv iv'
  exact ⟨kv,kd⟩

include Z in
private theorem gh_fibre_decode_branch {w δ P a f g b c t : M.Domain}
    (prod : M.IsCartesianProduct I P w δ) (fa : Fn0_d w w a)
    (tf : M.IsSetFunctionFromTo I t w P) (tc : M.IsLeftFunctionProjection I c t w w)
    (fb : Fn0_d w w b) (pair : GhCodePair w f g a b c) :
    ∃ q, M.IsSetFunctionFromTo I q w P ∧ M.IsLeftFunctionProjection I b q w w ∧
      GhFibreWord a f g w q t := by
  obtain ⟨s,ts⟩ := tp_right_l I Z prod tf
  obtain ⟨q,qf,qb,qs⟩ := gh_fibre_pair_zip Z prod (fn0_function_l K fb) ts.1
  refine ⟨q,qf,qb,?_⟩
  rintro i iw x y ⟨ix,iy⟩
  obtain ⟨d,dw,γ,γδ,dx⟩ := (prod x).mp (qf.output_mem_of_pairMember ix)
  obtain ⟨k,kw,γ',γ'δ,ky⟩ := (prod y).mp (tf.output_mem_of_pairMember iy)
  have id := (qb.2 i d).mpr ⟨x,γ,ix,dx⟩
  have ik := (tc.2 i k).mpr ⟨y,γ',iy,ky⟩
  have iγ := (qs.2 i γ).mpr ⟨x,d,ix,dx⟩
  have iγ' := (ts.2 i γ').mpr ⟨y,k,iy,ky⟩
  obtain rfl : γ = γ' := ts.1.1.2 i γ γ' iγ iγ'
  obtain ⟨v,vw,iv⟩ := fa.2.1 i iw
  obtain ⟨kv,kd⟩ := pair.2 i iw v vw d dw k kw iv id ik
  exact ⟨d,k,γ,v,dx,ky,iv,kv,kd⟩

/-- Actual projection for the exact atomic query, with its first name
fixed to a and its second name a variable real. This treats either a
positive or a complement input tree without changing a or the two
index columns. -/
theorem gh_atomic_fibre_projection {w δ P F T a f g : M.Domain}
    (hw : M.IsOmega w) (prod : M.IsCartesianProduct I P w δ)
    (fs : Fseq_space_d I w P F) (tree : Tree_d (M := M) F T)
    (idx : Kc_index_d I w f g) (fa : Fn0_d w w a) :
    ∃ S, Tree_d (M := M) F S ∧ GhFibreTree Z a f g w P F T S ∧ ∀ b,
      Tp_projection_d I w w P F S b ↔ Fn0_d w w b ∧
        ∃ c, GhCodePair w f g a b c ∧ Tp_projection_d I w w P F T c := by
  obtain ⟨S,st,read⟩ := gh_fibre_tree Z (a := a) (f := f) (g := g) fs tree
  refine ⟨S,st,read,fun b => ?_⟩
  constructor
  · rintro ⟨q,qf,qb,bp⟩
    obtain ⟨t,tf,rel⟩ := gh_fibre_word_encode Z hw prod idx fa (fun _ => id) qf
    obtain ⟨l,lp⟩ := tp_left_l I Z prod
    obtain ⟨c,_,code⟩ := ZF.fseq_compose_l I Z lp.1 tf
    have cp := (lp.projection_l I Z tf).mp code
    exact ⟨fn0_of_function_l K bp.1,c,gh_fibre_match_pair Z fa qf tf bp cp rel,
      t,tf,(gh_fibre_branch Z hw fs idx fa qf tf read rel).mp qb,cp⟩
  · rintro ⟨fb,c,pair,t,tf,tb,cp⟩
    obtain ⟨q,qf,bp,rel⟩ := gh_fibre_decode_branch Z prod fa tf cp fb pair
    exact ⟨q,qf,(gh_fibre_branch Z hw fs idx fa qf tf read rel).mpr tb,bp⟩

#print axioms gh_atomic_fibre_projection


/-- A fibre uses the same genuine ordinal-labelled alphabet and finite
words. Its tree is uniquely specified by a first-order set equation
whose parameters are the OD input tree, the anchor, and the coding
columns. No particular branch must be chosen to make the definition. -/
theorem gh_atomic_od_fibre_projection {w δ P F T a f g : M.Domain}
    (hw : M.IsOmega w) (oδ : M.IsOrdinal δ) (prod : M.IsCartesianProduct I P w δ)
    (fs : Fseq_space_d I w P F) (tree : Tree_d (M := M) F T)
    (idx : Kc_index_d I w f g) (fa : Fn0_d w w a)
    (oa : Od_d (M := M) a) (of : Od_d (M := M) f) (og : Od_d (M := M) g)
    (ot : Od_d (M := M) T) :
    ∃ S, Tree_d (M := M) F S ∧ Od_d (M := M) S ∧ ∀ b,
      Tp_projection_d I w w P F S b ↔ Fn0_d w w b ∧
        ∃ c, GhCodePair w f g a b c ∧ Tp_projection_d I w w P F T c := by
  let ow := hw.isOrdinal K
  have ow' : Ob_d (M := M) w w := ob_parameter_l Z w
  have oP := ob_product_l Z w ow' (ob_ordinal_l Z w oδ) prod
  let seg : UnarySchema 2 := ⟨closedₛ fseq_space_m (𝒞 := kpair_convention_l) (.bound 1) (.bound 2) .newest⟩
  let η : Env M 2 := ⟨fun i => [w,P].get i,fun _ => w⟩
  have oF : Ob_d (M := M) w F := by
    refine ob_closed_l Z w seg η (Fin.cases ow' (Fin.cases oP (fun i => i.elim0))) ?_
    intro G
    have sr : seg.denote η G ↔ Fseq_space_d I w P G := by
      simp only [seg,schema_read,fseq_space_sat_l I Z.1]
      rfl
    exact sr.trans ⟨fun h => Z.1.eq_of_same_members G F (fun q => (h q).trans (fs q).symm),
      fun eq => eq.symm ▸ fs⟩
  obtain ⟨S,st,read,proj⟩ := gh_atomic_fibre_projection Z hw prod fs tree idx fa
  let ψ : UnarySchema 7 := ⟨closedₛ ghFibreTree_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) .newest⟩
  let ρ : Env M 7 := ⟨fun i => [a,f,g,w,P,F,T].get i,fun _ => w⟩
  have os : Ob_d (M := M) w S := by
    refine ob_closed_l Z w ψ ρ (Fin.cases (ob_of_od_l Z w oa) (Fin.cases (ob_of_od_l Z w of)
      (Fin.cases (ob_of_od_l Z w og) (Fin.cases ow' (Fin.cases oP (Fin.cases oF
        (Fin.cases (ob_of_od_l Z w ot) (fun i => i.elim0)))))))) ?_
    intro X
    have sr : ψ.denote ρ X ↔ GhFibreTree Z a f g w P F T X := by
      simp only [ψ,schema_read,ghFibreTree_sat_l Z]
      rfl
    exact sr.trans ⟨fun h => Z.1.eq_of_same_members X S (fun q => (h q).trans (read q).symm),
      fun eq => eq.symm ▸ read⟩
  exact ⟨S,st,(ob_ordinal_parameter_l Z ow).mp os,proj⟩

#print axioms gh_atomic_od_fibre_projection


/-- Existence can be read from word encoding on an inhabited product
alphabet; uniqueness uses only that the two columns have the same
actual natural pairing convention. -/
theorem gh_fibre_pair_exists_unique {w a f g b : M.Domain}
    (hw : M.IsOmega w) (idx : Kc_index_d I w f g)
    (fa : Fn0_d w w a) (fb : Fn0_d w w b) :
    ∃ c, GhCodePair w f g a b c ∧ ∀ d, GhCodePair w f g a b d → d = c := by
  obtain ⟨z,_,zw⟩ := hw.1.1
  obtainₛ (point) s, sf, hl := ⟪i ∈ w ↦ d ∈ w | d = z⟫ using I
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct Z I w w
  obtain ⟨q,qf,qb,_⟩ := gh_fibre_pair_zip Z prod (fn0_function_l K fb) sf
  obtain ⟨t,tf,rel⟩ := gh_fibre_word_encode Z hw prod idx fa (fun _ => id) qf
  obtain ⟨l,lp⟩ := tp_left_l I Z prod
  obtain ⟨c,_,cr⟩ := ZF.fseq_compose_l I Z lp.1 tf
  have cp := (lp.projection_l I Z tf).mp cr
  have pair := gh_fibre_match_pair Z fa qf tf qb cp rel
  refine ⟨c,pair,fun d p' => ?_⟩
  have fd := fn0_function_l K p'.1
  have fc := cp.1
  apply fd.1.1.eq_of_pairMember_iff Z.1 fc.1.1
  intro i v
  have same x y (ix : Rd_entry_d i x d) (iy : Rd_entry_d i y c) : x = y := by
    have iw := fd.input_mem_of_pairMember ix
    obtain ⟨r,rw,ir⟩ := fa.2.1 i iw
    obtain ⟨s,sw,is⟩ := fb.2.1 i iw
    obtain ⟨xr,xs⟩ := p'.2 i iw r rw s sw x (fd.output_mem_of_pairMember ix) ir is ix
    obtain ⟨yr,ys⟩ := pair.2 i iw r rw s sw y (fc.output_mem_of_pairMember iy) ir is iy
    exact oc_pair_unique_l I Z ((idx.read x r s).mp ⟨xr,xs⟩).2.2
      ((idx.read y r s).mp ⟨yr,ys⟩).2.2
  constructor
  · intro iv
    obtain ⟨y,_,iy⟩ := fc.2.2 i (fd.input_mem_of_pairMember iv)
    exact (same v y iv iy).symm ▸ iy
  · intro iv
    obtain ⟨x,_,ix⟩ := fd.2.2 i (fc.input_mem_of_pairMember iv)
    exact (same x v ix iv) ▸ ix

/-- The first nontrivial native HC query and its negation admit exact OD
fibres as soon as the corresponding signed predicate tree is given.
The old code real is the unique `GhCodePair` of the fixed name and
the variable name, so taking the negative input really represents
the negation of the HC formula, not a different choice of pair. -/
theorem gh_hc_atomic_od_fibre {w δ P F T a f g E R : M.Domain}
    (side : Bool)
    (hw : M.IsOmega w) (oδ : M.IsOrdinal δ) (prod : M.IsCartesianProduct I P w δ)
    (fs : Fseq_space_d I w P F) (tree : Tree_d (M := M) F T)
    (idx : Kc_index_d I w f g) (fa : Fn0_d w w a)
    (oa : Od_d (M := M) a) (of : Od_d (M := M) f) (og : Od_d (M := M) g)
    (ot : Od_d (M := M) T)
    (real : Baire_d I w R)
    {HC : M.Domain → Prop} (trans : ∀ x, HC x → ∀ y, M.mem y x → HC y)
    (cover : ∀ a, M.mem a R → HC a)
    (wH : HC w) (fH : HC f) (gH : HC g)
    (present : ∀ c, Fn0_d w w c →
      (Tp_projection_d I w w P F T c ↔ if side then M.mem c E else ¬ M.mem c E)) :
    ∃ S, Tree_d (M := M) F S ∧ Od_d (M := M) S ∧ ∀ b,
      Tp_projection_d I w w P F S b ↔ M.mem b R ∧
        Kh_truth_d E HC (if side then hc_name_edge else .neg hc_name_edge)
          (fun i => [a,b,w,f,g].get i) := by
  obtain ⟨S,st,od,law⟩ := gh_atomic_od_fibre_projection Z hw oδ prod fs tree idx fa oa of og ot
  obtain ⟨P₀,_,read⟩ := hc_name_edges Z (ω := w) (R := R) (f := f) (g := g) (E := E)
  have aR := (real.2 a).mpr (fn0_function_l K fa)
  refine ⟨S,st,od,fun b => (law b).trans ?_⟩
  let v : Fin 5 → M.Domain := fun i => [a,b,w,f,g].get i
  have rf : Fn0_d w w b ↔ M.mem b R :=
    ⟨fun fb => (real.2 b).mpr (fn0_function_l K fb),fun hb => fn0_of_function_l K ((real.2 b).mp hb)⟩
  rw [rf]
  refine and_congr_right (fun hb => ?_)
  have edge : Kh_truth_d E HC hc_name_edge v ↔ ∃ c, GhCodePair w f g a b c ∧ M.mem c E :=
    (hc_name_edge_truth Z trans real cover wH fH gH read a b aR hb).trans
      ((read a b).trans (and_iff_right aR) |>.trans (and_iff_right hb))
  obtain ⟨c,cp,uniq⟩ := gh_fibre_pair_exists_unique Z hw idx fa (rf.mpr hb)
  have fiber : (∃ d, GhCodePair w f g a b d ∧ Tp_projection_d I w w P F T d) ↔
      (if side then M.mem c E else ¬ M.mem c E) := by
    constructor
    · rintro ⟨d,dp,dt⟩
      obtain rfl : d = c := uniq d dp
      exact (present d dp.1).mp dt
    · intro h
      exact ⟨c,cp,(present c cp.1).mpr h⟩
  have atom : Kh_truth_d E HC hc_name_edge v ↔ M.mem c E :=
    edge.trans ⟨fun ⟨d,dp,dt⟩ => uniq d dp ▸ dt,fun ce => ⟨c,cp,ce⟩⟩
  cases side
  · exact fiber.trans (not_congr atom).symm
  · exact fiber.trans atom.symm

#print axioms gh_hc_atomic_od_fibre

end UltimateL.Intro.RankMarker
