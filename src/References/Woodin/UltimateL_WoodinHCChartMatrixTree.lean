import UltimateL_WoodinHCChartLeastStep
import UltimateL_WoodinHCChartMatrixAddress
import UltimateL_WoodinHCGuardTrack
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTags
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionIntersection

/-! The actual all-row conjunction used by the packed chart atoms.
A finite global node checks every complete finite row prefix it can
read, not an absence-of-conflicts approximation to eventual edges. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhChartTapeRead / ghChartTapeRead_m (f g q r k u) in M :=
  ⟪∃ n v a, rd_entry0_sat_l(n,v,q) ∧ rd_entry0_sat_l(n,r,f) ∧
    rd_entry0_sat_l(n,k,g) ∧ kpair0_sat_l(v,a,u)⟫

set_predicate GhChartTapeInput / ghChartTapeInput_m (q k a) in M :=
  ⟪∃ v u, rd_entry0_sat_l(k,v,q) ∧ kpair0_sat_l(v,a,u)⟫

set_predicate GhChartMatrixWord / ghChartMatrixWord_m (w Q D f g q) in M using I, Z.1 :=
  ⟪(∀ r k u a α a', GhChartTapeRead(f,g,q,r,k,u) → kpair0_sat_l(u,a,α) →
      GhChartTapeInput(q,k,a') → a = a') ∧
    (∀ r T n s, rd_entry0_sat_l(r,T,D) → n ∈ w →
      Formula.satisfies_isFunctionFromTo_iff(s,n,Q) →
      (∀ k v, rd_entry0_sat_l(k,v,s) → GhChartTapeRead(f,g,q,r,k,v)) → s ∈ T)⟫

private theorem gh_matrix_read_mono {a b i v : M.Domain}
    (ab : M.MemberSubset a b) (iv : Rd_entry_d i v a) : Rd_entry_d i v b :=
  iv.elim fun p hp => ⟨p,hp.1,ab p hp.2⟩

include Z in
private theorem gh_chart_matrix_word_mono {w Q D f g r q : M.Domain}
    (sub : M.MemberSubset r q) (h : GhChartMatrixWord Z w Q D f g q) :
    GhChartMatrixWord Z w Q D f g r := by
  have tape {i k v} (tv : GhChartTapeRead f g r i k v) : GhChartTapeRead f g q i k v := by
    obtain ⟨u,s,a,us,ui,uk,sa⟩ := tv
    exact ⟨u,s,a,gh_matrix_read_mono sub us,ui,uk,sa⟩
  constructor
  · rintro i k u a α a' uv ua ⟨s,t,ks,sa⟩
    exact h.1 i k u a α a' (tape uv) ua ⟨s,t,gh_matrix_read_mono sub ks,sa⟩
  · intro i T n s iT nw sf all
    exact h.2 i T n s iT nw sf (fun k v kv => tape (all k v kv))

/-- This actual tree keeps every condition on local reads; each
condition is hereditary down genuine finite prefixes. -/
theorem gh_chart_matrix_tree {w Q D f g G : M.Domain} :
    ∃ S, Tree_d (M := M) G S ∧
      ∀ q, M.mem q S ↔ M.mem q G ∧ GhChartMatrixWord Z w Q D f g q := by
  obtainₛ S, read := ⟪q ∈ G | (∀ r k u a α a', GhChartTapeRead(f,g,q,r,k,u) →
      kpair0_sat_l(u,a,α) → GhChartTapeInput(q,k,a') → a = a') ∧
    (∀ r T n s, rd_entry0_sat_l(r,T,D) → n ∈ w →
      Formula.satisfies_isFunctionFromTo_iff(s,n,Q) →
      (∀ k v, rd_entry0_sat_l(k,v,s) → GhChartTapeRead(f,g,q,r,k,v)) → s ∈ T)⟫ using I
  have read' (q : M.Domain) : M.mem q S ↔ M.mem q G ∧ GhChartMatrixWord Z w Q D f g q := by
    refine (read q).trans (and_congr_right (fun _ => and_congr ?_ Iff.rfl))
    constructor
    · intro h r k u a α a' hr hu ha x
      rw [h r k u a α a' hr hu ha]
    · intro h r k u a α a' hr hu ha
      exact Z.1.eq_of_same_members a a' (h r k u a α a' hr hu ha)
  refine ⟨S,⟨fun q qt => ((read' q).mp qt).1,fun q qt r rG sub => ?_⟩,read'⟩
  exact (read' r).mpr ⟨rG,gh_chart_matrix_word_mono Z sub ((read' q).mp qt).2⟩

/-- Decode an actual row function from a whole matrix branch. The
addresses are picked inside the model by its natural pairing. -/
theorem gh_chart_matrix_decode_row {w Q A f g q r : M.Domain}
    (hw : M.IsOmega w) (idx : Kc_index_d I w f g)
    (prod : M.IsCartesianProduct I A w Q)
    (qf : M.IsSetFunctionFromTo I q w A) (rw : M.mem r w) :
    ∃ b, M.IsSetFunctionFromTo I b w Q ∧ ∀ k v,
      Rd_entry_d k v b ↔ M.mem k w ∧ GhChartTapeRead f g q r k v := by
  obtainₛ (point) b, bf, law := ⟪k ∈ w ↦ v ∈ Q | GhChartTapeRead(f,g,q,r,k,v)⟫ using I
  case value =>
    intro k kw
    let o := hw.isOrdinal K
    obtain ⟨n,code⟩ := oc_pair_exists_l I Z (o.mem rw) (o.mem kw)
    obtain ⟨nr,nk⟩ := (idx.read n r k).mpr ⟨rw,kw,code⟩
    obtain ⟨u,uA,nu⟩ := qf.2.2 n (idx.fst.bound_l nr).1
    obtain ⟨a,_,v,vQ,uv⟩ := (prod u).mp uA
    refine ⟨v,vQ,⟨n,u,a,nu,nr,nk,uv⟩,?_⟩
    rintro v' ⟨n',u',a',nu',nr',nk',uv'⟩
    have en : n' = n := oc_pair_unique_l I Z ((idx.read n' r k).mp ⟨nr',nk'⟩).2.2 code
    subst n'
    have eu : u' = u := qf.1.2 n u' u nu' nu
    subst u'
    exact (kpair_injective_l M uv uv').2
  exact ⟨b,bf,law⟩

/-- Each actual family row has a branch witnessing the same input
real whenever the all-row tree projects. A single actual internal
prefix suffices even for a model-nonstandard finite old row word. -/
theorem gh_chart_matrix_projection_sound {w η Q A F G D f g S c : M.Domain}
    (hw : M.IsOmega w) (idx : Kc_index_d I w f g)
    (pQ : M.IsCartesianProduct I Q w η) (prod : M.IsCartesianProduct I A w Q)
    (fs : Fseq_space_d I w Q F) (gs : Fseq_space_d I w A G)
    (read : ∀ q, M.mem q S ↔ M.mem q G ∧ GhChartMatrixWord Z w Q D f g q)
    (hit : Tp_projection_d I w w A G S c) :
    ∀ r T, M.mem r w → Rd_entry_d r T D → Tp_projection_d I w w Q F T c := by
  rintro r T rw rT
  obtain ⟨q,qf,qb,cp⟩ := hit
  obtain ⟨b,bf,br⟩ := gh_chart_matrix_decode_row Z hw idx prod qf rw
  have bt : Branch_d (M := M) F T b := by
    intro t tF tb
    obtain ⟨n,nw,tf⟩ := (fs t).mp tF
    obtain ⟨L,Lw,bound⟩ := gh_chart_row_addresses_bounded Z hw idx rw nw
    obtain ⟨s,sf,cut,_⟩ := ds_prefix_l I Z hw qf Lw
    have sq := (ds_restrict_iff_l I sf qf.1).mp cut
    have ok := ((read s).mp (qb s ((gs s).mpr ⟨L,Lw,sf⟩) sq)).2
    apply ok.2 r T n t rT nw tf
    intro k v kv
    have kB := gh_matrix_read_mono tb kv
    obtain ⟨_,u,x,a,ux,ur,uk,xv⟩ := (br k v).mp kB
    exact ⟨u,x,a,(cut.2 u x).mpr ⟨bound k (tf.input_mem_of_pairMember kv) u ur uk,ux⟩,ur,uk,xv⟩
  have bp : M.IsLeftFunctionProjection I c b w w := by
    refine ⟨cp.1,fun k a => ⟨?_,?_⟩⟩
    · intro ka
      have kw := cp.1.input_mem_of_pairMember ka
      obtain ⟨v,vQ,kv⟩ := bf.2.2 k kw
      obtain ⟨a',_,α,_,va⟩ := (pQ v).mp vQ
      obtain ⟨u,x,ku,ua⟩ := (cp.2 k a).mp ka
      -- The further prefix must simultaneously read the input digit k
      -- and the selected row address; an external finite list is fine here.
      obtain ⟨_,d,x',b',dx',dr,dk,dv⟩ := (br k v).mp kv
      let rs := [(k,u),(d,x')]
      have hReads : ∀ a ∈ rs, Rd_entry_d a.1 a.2 q := by
        intro a h
        simp [rs] at h
        rcases h with h | h
        · subst a; exact ku
        · subst a; exact dx'
      obtain ⟨s,st,_,seen⟩ := branch_prefix_contains_reads Z hw gs qf qb rs hReads
      have ok := ((read s).mp st).2
      have eq := ok.1 r k v a' α a ⟨d,x',b',seen (d,x') (by simp [rs]),dr,dk,dv⟩
        va ⟨u,x,seen (k,u) (by simp [rs]),ua⟩
      exact ⟨v,α,kv,Z.1.eq_of_same_members a' a eq ▸ va⟩
    · rintro ⟨v,α,kv,va⟩
      obtain ⟨kw,d,x,b',dx,dr,dk,dv⟩ := (br k v).mp kv
      obtain ⟨a',_,ka'⟩ := cp.1.2.2 k kw
      obtain ⟨u,x',ku,ua⟩ := (cp.2 k a').mp ka'
      let rs := [(k,u),(d,x)]
      have hReads : ∀ r ∈ rs, Rd_entry_d r.1 r.2 q := by
        intro r h
        simp [rs] at h
        rcases h with h | h
        · subst r; exact ku
        · subst r; exact dx
      obtain ⟨s,st,_,seen⟩ := branch_prefix_contains_reads Z hw gs qf qb rs hReads
      have ok := ((read s).mp st).2
      have eq := ok.1 r k v a α a' ⟨d,x,b',seen (d,x) (by simp [rs]),dr,dk,dv⟩
        va ⟨u,x',seen (k,u) (by simp [rs]),ua⟩
      exact (Z.1.eq_of_same_members a a' eq).symm ▸ ka'
  exact ⟨b,bf,bt,bp⟩

#print axioms gh_chart_matrix_projection_sound


/-- Assemble an actual common tape from the selected row branches.
The least-branch array is unique Replacement, not countable choice. -/
theorem gh_chart_matrix_projection_complete {w η Q A F G D X f g S c : M.Domain}
    (hw : M.IsOmega w) (oη : M.IsOrdinal η) (idx : Kc_index_d I w f g)
    (pQ : M.IsCartesianProduct I Q w η) (prod : M.IsCartesianProduct I A w Q)
    (fs : Fseq_space_d I w Q F) (_gs : Fseq_space_d I w A G)
    (read : ∀ q, M.mem q S ↔ M.mem q G ∧ GhChartMatrixWord Z w Q D f g q)
    (df : M.IsSetFunctionFromTo I D w X) (cf : Fn0_d w w c)
    (hits : ∀ r T, Rd_entry_d r T D → Tp_projection_d I w w Q F T c) :
    Tp_projection_d I w w A G S c := by
  obtain ⟨W,B,ws,bf,bRead⟩ := gh_chart_leftmost_row_array Z hw oη pQ fs df hits
  obtain ⟨t,tf,tRead⟩ := gh_chart_row_branch_tape Z idx ws bf
  obtain ⟨q,fq,zip⟩ := td_zip_exists_l Z prod cf (fn0_of_function_l K tf)
  have sameTape {r k v} (h : GhChartTapeRead f g q r k v) :
      ∃ p, Rd_entry_d r p B ∧ Rd_entry_d k v p := by
    obtain ⟨n,l,a,nl,nr,nk,lm⟩ := h
    obtain ⟨a',v',na,nv,lm'⟩ := (zip n l).mp nl
    have ev : v' = v := (kpair_injective_l M lm' lm).2
    subst v'
    obtain ⟨_,r',k',p,nr',nk',rp,kv⟩ := (tRead n v).mp nv
    have er : r' = r := (fn0_function_l K idx.fst).1.2 n r' r nr' nr
    have ek : k' = k := (fn0_function_l K idx.snd).1.2 n k' k nk' nk
    subst r'; subst k'
    exact ⟨p,rp,kv⟩
  have ok : GhChartMatrixWord Z w Q D f g q := by
    constructor
    · rintro r k u a α a' ru ua ⟨v,x,kv,va⟩
      obtain ⟨p,rp,ku⟩ := sameTape ru
      obtain ⟨_,T,rT,least⟩ := (bRead r p).mp rp
      obtain ⟨b,y,kb,_,vb⟩ := (zip k v).mp kv
      have eb : b = a' := (kpair_injective_l M vb va).1
      subst b
      have ka := (least.1.2.2.2 k a).mpr ⟨u,α,ku,ua⟩
      have ea := (fn0_function_l K cf).1.2 k a a' ka kb
      subst a'
      exact fun _ => Iff.rfl
    · intro r T n s rT nw sf covers
      obtain ⟨p,_,rp⟩ := bf.2.2 r (df.input_mem_of_pairMember rT)
      obtain ⟨_,T',rT',least⟩ := (bRead r p).mp rp
      have eT : T' = T := df.1.2 r T' T rT' rT
      subst T'
      apply least.1.2.1 s ((fs s).mpr ⟨n,nw,sf⟩)
      intro u us
      obtain ⟨k,v,uv⟩ := sf.1.1 u us
      obtain ⟨p',rp',kv⟩ := sameTape (covers k v ⟨u,uv,us⟩)
      have ep : p' = p := bf.1.2 r p' p rp' rp
      subst p'
      obtain ⟨u',u'v,u'p⟩ := kv
      exact kpair_unique_l M Z.1 u'v uv ▸ u'p
  have qb : Branch_d (M := M) G S q := fun r rG sub =>
    (read r).mpr ⟨rG,gh_chart_matrix_word_mono Z sub ok⟩
  exact (tp_zip_branch_l Z prod cf).mpr ⟨t,q,fn0_of_function_l K tf,fq,zip,qb⟩

#print axioms gh_chart_matrix_projection_complete

set_predicate GhChartMatrixSet / ghChartMatrixSet_m (w Q D f g G S) in M using I, Z.1 :=
  ⟪∀ q, q ∈ S ↔ q ∈ G ∧
    (∀ r k u a α a', GhChartTapeRead(f,g,q,r,k,u) → kpair0_sat_l(u,a,α) →
      GhChartTapeInput(q,k,a') → a = a') ∧
    (∀ r T n s, rd_entry0_sat_l(r,T,D) → n ∈ w →
      Formula.satisfies_isFunctionFromTo_iff(s,n,Q) →
      (∀ k v, rd_entry0_sat_l(k,v,s) → GhChartTapeRead(f,g,q,r,k,v)) → s ∈ T)⟫

/-- Countable conjunction for *the actual packed chart row table*.
The one synchronized OD tree carries all ordinal witnesses; a
whole old finite word is checked inside a single finite new node. -/
theorem gh_chart_matrix_od_projection {w η Q A F G D X f g : M.Domain}
    (hw : M.IsOmega w) (oη : M.IsOrdinal η) (idx : Kc_index_d I w f g)
    (pQ : M.IsCartesianProduct I Q w η) (prod : M.IsCartesianProduct I A w Q)
    (fs : Fseq_space_d I w Q F) (gs : Fseq_space_d I w A G)
    (df : M.IsSetFunctionFromTo I D w X)
    (od : Od_d (M := M) D) (of : Od_d (M := M) f) (og : Od_d (M := M) g) :
    ∃ S, Tree_d (M := M) G S ∧ Od_d (M := M) S ∧ ∀ c,
      Tp_projection_d I w w A G S c ↔ Fn0_d w w c ∧
        (∀ r T, Rd_entry_d r T D → Tp_projection_d I w w Q F T c) := by
  obtain ⟨S,st,read⟩ := gh_chart_matrix_tree (w := w) (G := G) (D := D) (f := f) (g := g) (Q := Q) Z
  have read' : GhChartMatrixSet Z w Q D f g G S := read
  let ρ : Env M 6 := ⟨fun i => [w,Q,D,f,g,G].get i,fun _ => w⟩
  let ψ : UnarySchema 6 := ⟨closedₛ ghChartMatrixSet_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) .newest⟩
  let ωo := hw.isOrdinal K
  have oW : Ob_d (M := M) w w := ob_parameter_l Z w
  have oQ := ob_product_l Z w oW (ob_ordinal_l Z w oη) pQ
  have oA := ob_product_l Z w oW oQ prod
  let seg : UnarySchema 2 := ⟨closedₛ fseq_space_m (𝒞 := kpair_convention_l) (.bound 1) (.bound 2) .newest⟩
  let σ : Env M 2 := ⟨fun k => [w,A].get k,fun _ => w⟩
  have oG : Ob_d (M := M) w G := by
    refine ob_closed_l Z w seg σ (Fin.cases oW (Fin.cases oA (fun k => k.elim0))) ?_
    intro U
    have r : seg.denote σ U ↔ Fseq_space_d I w A U := by
      simp only [seg,schema_read,fseq_space_sat_l I Z.1]
      rfl
    exact r.trans ⟨fun h => Z.1.eq_of_same_members U G (fun q => (h q).trans (gs q).symm),
      fun eq => eq.symm ▸ gs⟩
  have oS : Ob_d (M := M) w S := by
    refine ob_closed_l Z w ψ ρ (Fin.cases oW (Fin.cases oQ (Fin.cases (ob_of_od_l Z w od)
      (Fin.cases (ob_of_od_l Z w of) (Fin.cases (ob_of_od_l Z w og)
        (Fin.cases oG (fun k => k.elim0))))))) ?_
    intro U
    have r : ψ.denote ρ U ↔ GhChartMatrixSet Z w Q D f g G U := by
      simp only [ψ,schema_read,ghChartMatrixSet_sat_l Z]
      rfl
    exact r.trans ⟨fun h => Z.1.eq_of_same_members U S (fun q => (h q).trans (read' q).symm),
      fun eq => eq.symm ▸ read'⟩
  refine ⟨S,st,(ob_ordinal_parameter_l Z ωo).mp oS,fun c => ⟨?_,?_⟩⟩
  · intro hit
    have cf : Fn0_d w w c := hit.elim (fun _ h => fn0_of_function_l K h.2.2.1)
    exact ⟨cf,fun r T rT => gh_chart_matrix_projection_sound Z hw idx pQ prod fs gs read hit
      r T (df.input_mem_of_pairMember rT) rT⟩
  · intro h
    exact gh_chart_matrix_projection_complete Z hw oη idx pQ prod fs gs read df h.1 h.2

#print axioms gh_chart_matrix_od_projection

end UltimateL.Intro.RankMarker
