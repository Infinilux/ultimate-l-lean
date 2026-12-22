import YesMetaZFC.SetTheory.CumulativeOmega
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedRepresentation
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalTower
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection

/-! # The reflecting-embedding measure tower in Woodin–Steel 3.1

The measures of **all** finite seeds come from one actual set-coded
embedding. For a branch in the covered height, its prefixes select a
coherent, jointly countably complete tower. The full range of the
seed family is not asserted countable in the present universe. -/

namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem same_prefix {n L a b f : M.Domain} (fa : Fn0_d n L a)
    (fb : Fn0_d n L b) (whole : M.IsSetFunction I f)
    (af : M.MemberSubset a f) (bf : M.MemberSubset b f) : a = b :=
  ((ds_restrict_iff_l I (fn0_function_l (ZF.modelsKP Z) fa) whole).mpr af).eq Z.1
    ((ds_restrict_iff_l I (fn0_function_l (ZF.modelsKP Z) fb) whole).mpr bf)

include Z in
private theorem compose_inclusion {m n L i a b : M.Domain} (small : M.MemberSubset m n)
    (fid : Fn0_d m n i) (self : ∀ x, M.mem x m → Rd_entry_d x x i)
    (fa : Fn0_d n L a) (fb : Fn0_d m L b) :
    Cp0_d m n L i a b ↔ M.MemberSubset b a := by
  constructor
  · intro comp p hp
    obtain ⟨x,xm,y,_,pair⟩ := fb.1 p hp
    obtain ⟨q,eq,hq⟩ := (comp.value_l fid fa (self x xm)).mp ⟨p,pair,hp⟩
    exact kpair_unique_l M Z.1 eq pair ▸ hq
  · intro sub
    refine ⟨fb,fun x hx => ?_⟩
    obtain ⟨y,yL,p,pair,hp⟩ := fb.2.1 x hx
    exact ⟨x,small x hx,y,yL,self x hx,⟨p,pair,sub p hp⟩,p,pair,hp⟩

/-- Joint countable completeness for the tower means that every
internally given sequence of large sets (one at each level) has a
single branch through all of them, not merely a point at each level. -/
def JointlyComplete (w κ N : M.Domain) : Prop :=
  ∀ C E, Fn0_d w C E →
      (∀ n D, Rd_entry_d n D E → ∃ U, Rd_entry_d n U N ∧ M.mem D U) →
      ∃ b, Fn0_d w κ b ∧ ∀ n D, Rd_entry_d n D E →
        ∃ r, M.mem r D ∧ Fn0_d n κ r ∧ M.MemberSubset r b

/-- Form the tower in the object model, including all its internal
natural-number indices. It uses the *same* family F for every branch f. -/
theorem tower_along_branch {w δ X A Y B j κ k L S F U₀ G f : M.Domain}
    (hw : M.IsOmega w) (rank : V_d I δ X) (lim : M.IsLimitOrdinal δ)
    (emb : Spred_emb_d I w X A Y B j) (tr : M.TransitiveSet Y)
    (crit : Wd_crit_d I X j κ k) (Lk : M.MemberSubset L k)
    (space : Fseq_space_d I w L S) (sY : M.MemberSubset S Y)
    (allBranches : M.IsFunctionSpace I G w L) (gY : M.mem G Y)
    (family : Es_family_d I j κ L S F) (range : M.IsRangeOf I U₀ F)
    (ff : Fn0_d w L f) :
    ∃ N, Fn0_d w U₀ N ∧
      (∀ n U, Rd_entry_d n U N ↔ M.mem n w ∧ ∃ a, Fn0_d n L a ∧
        M.MemberSubset a f ∧ Rd_entry_d a U F) ∧
      Td_coherent_tower_d κ N ∧ JointlyComplete (M := M) w κ N := by
  let K := ZF.modelsKP Z
  let real := fn0_function_l K ff
  obtainₛ (point) N,hN,rows := ⟪n ∈ w ↦ U ∈ U₀ | ∃ a, Fn0_d(n,L,a) ∧ a ⊆ f ∧ rd_entry0_sat_l(a,U,F)⟫ using I
  case value =>
    intro n nw
    obtain ⟨a,cut⟩ := ZF.exists_restriction Z I f n
    have pref := cut.isSetFunctionFromTo real ((hw.isOrdinal K).transitive.memberSubset nw)
    have sub := (ds_restrict_iff_l I pref real.1).mp cut
    obtain ⟨U,aU⟩ := (family.2.1 a).mp ((space a).mpr ⟨n,nw,pref⟩)
    refine ⟨U,(range U).mpr ⟨a,aU⟩,⟨a,fn0_of_function_l K pref,sub,aU⟩,?_⟩
    rintro V ⟨b,fb,bf,bV⟩
    exact family.1.2 _ _ _ aU ((same_prefix Z fb (fn0_of_function_l K pref) real.1 bf sub) ▸ bV)
  have coh := es_coherent_l I Z hw rank lim emb tr crit Lk sY family
  refine ⟨N,fn0_of_function_l K hN,rows,?_,?_⟩
  · intro n m U V nU mV nm
    obtain ⟨nw,a,fa,af,aU⟩ := (rows n U).mp nU
    obtain ⟨mw,b,fb,bf,bV⟩ := (rows m V).mp mV
    obtainₛ D,dsp := ⟪n ⟶ κ⟫ using I
    obtainₛ H,hsp := ⟪m ⟶ κ⟫ using I
    have dw := (rq_words_l Z).mpr dsp
    have hw' := (rq_words_l Z).mpr hsp
    refine ⟨D,H,dw,hw',fun E eD => ?_⟩
    obtainₛ i,iF,edge := ⟪p ∈ n ↦ q ∈ m | p = q⟫ using I
    case bound => exact fun x y hx eq => eq ▸ nm x hx
    have ident x (hx : M.mem x n) := (edge x x).mpr ⟨hx,rfl⟩
    have ab : M.MemberSubset a b := by
      intro p hp
      obtain ⟨x,hx,y,_,pr⟩ := fa.1 p hp
      obtain ⟨z,_,q,qr,qb⟩ := fb.2.1 x (nm x hx)
      have eq := real.1.2 x y z ⟨p,pr,af p hp⟩ ⟨q,qr,bf q qb⟩
      exact kpair_unique_l M Z.1 (eq ▸ pr) qr ▸ qb
    obtain ⟨T,hT,large⟩ := coh n m i b a U V E nw mw (fn0_of_function_l K iF) fb
      ((compose_inclusion Z nm (fn0_of_function_l K iF) ident fb fa).mpr ab) bV aU
      (fun t ht => (dw t).mp (eD t ht))
    refine ⟨T,fun s => (hT s).trans ((and_congr_left fun _ => (hw' s).symm).trans
      (and_congr_right fun sH => exists_congr fun t =>
        and_congr_right fun ht => compose_inclusion Z nm (fn0_of_function_l K iF) ident
          ((hw' s).mp sH) ((dw t).mp (eD t ht)))),large.symm⟩
  · intro C E funE large
    have levels : Ef_levels_d w κ E := by
      refine ⟨⟨C,funE⟩,fun n D nD t tD => ?_⟩
      obtain ⟨U,nU,DU⟩ := large n D nD
      obtain ⟨_,a,fa,_,aU⟩ := (rows n U).mp nU
      obtain ⟨_,m,X₀,fm,xs,filter⟩ := (family.2.2 a U).mp aU
      exact fm.domain_eq_l Z.1 fa ▸ (xs t).mp (((filter D).mp DU).1 t tD)
    have cover : Es_fiber_d I w L F E f := by
      refine ⟨ff,fun n nw => ?_⟩
      obtain ⟨D,_,nD⟩ := funE.2.1 n nw
      obtain ⟨U,nU,DU⟩ := large n D nD
      obtain ⟨_,a,fa,af,aU⟩ := (rows n U).mp nU
      exact ⟨D,a,U,nD,fa,af,aU,DU⟩
    obtain ⟨b,_,fn,hit⟩ := ef_common_fiber_l I Z hw rank lim emb tr crit Lk allBranches gY levels
      ((es_fiber_iff_l I K space family levels).mp cover)
    refine ⟨b,fn,fun n D nD => ?_⟩
    obtain ⟨D',r,nD',hr,fr,rb⟩ := hit n (funE.bound_l nD).1
    exact ⟨r,(fn0_function_l K funE).1.2 _ _ _ nD' nD ▸ hr,fr,rb⟩


/-- The original tree is allowed as a predicate rather than a member of
the source rank. Transfer its trace on a bounded product before testing
the moved seed. Agreement of the reflecting predicate on the one
tagged node, not a hypothesis of concentration, supplies the hit. -/
theorem reflecting_section {w δ X A Y B j κ k L S F n s a U t : M.Domain}
    (hw : M.IsOmega w) (rank : V_d I δ X) (lim : M.IsLimitOrdinal δ)
    (emb : Spred_emb_d I w X A Y B j) (tr : M.TransitiveSet Y)
    (crit : Wd_crit_d I X j κ k) (Lk : M.MemberSubset L k)
    (space : Fseq_space_d I w L S) (sY : M.MemberSubset S Y)
    (family : Es_family_d I j κ L S F)
    (nw : M.mem n w) (fs : Fn0_d n w s) (fa : Fn0_d n L a)
    (aU : Rd_entry_d a U F) (tag : KPair_d M t s a) (hit : M.mem t B) :
    ∃ D E, Rq_words_d n κ D ∧ M.mem E U ∧
      ∀ v, M.mem v E ↔ M.mem v D ∧ ∃ p, M.mem p A ∧ KPair_d M p s v := by
  let K := ZF.modelsKP Z
  have tx := v_transitive_l I rank
  have wκ := ed_critical_omega_l I Z hw emb tx tr crit
  have nκ := crit.ordinal.transitive w wκ n nw
  have smap : M.IsSetFunctionFromTo I j X Y := by obtain ⟨_,_,_,_,_,_,v⟩ := emb; exact v.1.1
  have fixed := ed_small_function_fixed_l I Z hw rank lim emb tr crit nκ wκ fs
  obtain ⟨_,m,D,fm,wd,filter⟩ := (family.2.2 a U).mp aU
  have mn := fm.domain_eq_l Z.1 fa
  subst m
  have dX := ZF.v_function_space_mem_l I Z rank lim crit.source (crit.ordinal.transitive n nκ)
    ((rq_words_l Z).mp wd)
  obtainₛ W,rspace := ⟪n ⟶ w⟫ using I
  have wX := ZF.v_function_space_mem_l I Z rank lim (tx κ crit.source w wκ)
    ((hw.isOrdinal K).transitive.memberSubset nw) rspace
  have sW := (rspace s).mpr (fn0_function_l K fs)
  obtainₛ P,prod := ⟪W × D⟫ using I
  have pX := ZF.v_product_mem_l I Z rank lim wX dX prod
  obtainₛ T,trace := ⟪v ∈ P | v ∈ A⟫
  have tX := v_subset_mem_l I rank pX (fun v hv => ((trace v).mp hv).1)
  obtainₛ E,sec := ⟪v ∈ D | ∃ p ∈ T, kpair0_sat_l(p,s,v)⟫
  have eD : M.MemberSubset E D := fun v hv => ((sec v).mp hv).1
  obtain ⟨D',_,jD⟩ := smap.2.2 D dX
  obtain ⟨P',_,jP⟩ := smap.2.2 P pX
  obtain ⟨T',_,jT⟩ := smap.2.2 T tX
  obtain ⟨E',_,jE⟩ := smap.2.2 E (v_subset_mem_l I rank dX eD)
  have ad := es_seed_l I Z hw emb tx tr (crit.fixed n nκ) crit.image jD wd Lk
    (sY a ((space a).mpr ⟨n,nw,fn0_function_l K fa⟩)) fa
  have trace' := spred_trace_l I Z hw emb tr jP jT trace
  let φ : Formula 1 3 := .forallMem (.bound 0) (.existsMem (.bound 2) (kpair0_m .newest (.bound 4) (.bound 1)))
  have cover := spred_delta_l I Z hw emb tx tr φ (by simp -implicitDefEqProofs [φ])
    (.forallMem _ (.existsMem _ (kpair0_delta_l ..)))
    ⟨Fin.cases D (Fin.cases P (fun _ => s)),fun _ => D⟩
    ⟨Fin.cases D' (Fin.cases P' (fun _ => s)),fun _ => D'⟩
    (Fin.cases jD (Fin.cases jP (fun _ => fixed)))
  simp only [schema_read,φ,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1] at cover
  have all v (vD : M.mem v D) : ∃ p, M.mem p P ∧ KPair_d M p s v := by
    obtain ⟨p,pr⟩ := I.total s v
    exact ⟨p,(prod p).mpr ⟨s,sW,v,vD,pr⟩,pr⟩
  obtain ⟨p,pP,psa⟩ := cover.mp all a ad
  have inT : M.mem t T' := (trace' t).mpr ⟨kpair_unique_l M Z.1 psa tag ▸ pP,hit⟩
  let ψ : Formula 1 4 := .forallMem (.bound 0) (.iff (.mem .newest (.bound 2))
    (Formula.existsMem (.bound 3) (kpair0_m .newest (.bound 5) (.bound 1))))
  have moved := spred_delta_l I Z hw emb tx tr ψ (by simp -implicitDefEqProofs [ψ,Definitional.Formula.FreeClosed])
    (.forallMem _ (.iff (.mem ..) (.existsMem _ (kpair0_delta_l ..))))
    ⟨Fin.cases D (Fin.cases E (Fin.cases T (fun _ => s))),fun _ => D⟩
    ⟨Fin.cases D' (Fin.cases E' (Fin.cases T' (fun _ => s))),fun _ => D'⟩
    (Fin.cases jD (Fin.cases jE (Fin.cases jT (fun _ => fixed))))
  simp only [schema_read,ψ,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1] at moved
  have es v (vD : M.mem v D) := (sec v).trans ⟨And.right,fun h => ⟨vD,h⟩⟩
  refine ⟨D,E,wd,(ed_filter_member_l I smap.1 filter eD jE).mpr
    ((moved.mp es a ad).mpr ⟨t,inT,tag⟩),fun v => (sec v).trans (and_congr_right fun vD => ?_)⟩
  constructor
  · rintro ⟨p,pT,pr⟩
    exact ⟨p,((trace p).mp pT).2,pr⟩
  · rintro ⟨p,pA,pr⟩
    exact ⟨p,(trace p).mpr ⟨(prod p).mpr ⟨s,sW,v,vD,pr⟩,pA⟩,pr⟩


/-- This *single* universe of finite-word measures depends on κ, not
on the branch, the covered height, or the choice of reflecting map. -/
def CompletePool (w κ pool : M.Domain) : Prop :=
  ∀ U, M.mem U pool ↔ ∃ n D, M.mem n w ∧ Rq_words_d n κ D ∧
    FilterZF.Maximal_d (ℳ := M) D U ∧ Ed_complete_d κ D U

include Z in
theorem complete_pool_exists {w : M.Domain} (hw : M.IsOmega w) (κ : M.Domain) :
    ∃ pool, CompletePool (M := M) w κ pool := by
  let hZF := Z
  obtain ⟨S,words⟩ := ZF.fseq_space_exists_l I Z hw κ
  obtainₛ P,pp := ⟪𝒫(S)⟫
  obtainₛ B,pb := ⟪𝒫(P)⟫
  obtainₛ pool,read := ⟪U ∈ B | ∃ n ∈ w, ∃ D, Rq_words_d(n,κ,D) ∧ FilterZF.maximal_sat_d(D,U) ∧ Ed_complete_d(κ,D,U)⟫
  refine ⟨pool, fun U => (read U).trans ⟨fun ⟨_,n,wn,D,wd,h⟩ => ⟨n,D,wn,wd,h⟩,?_⟩⟩
  rintro ⟨n,D,nw,ws,ul,cl⟩
  exact ⟨(pb U).mpr fun A AU => (pp A).mpr fun a aA =>
    (words a).mpr ⟨n,nw,fn0_function_l (ZF.modelsKP Z) ((ws a).mp (ul.1.1 A AU a aA))⟩,
      n,nw,D,ws,ul,cl⟩

/-- Two-column coding of the already supplied raw tree. The *same*
predicate will also encode an ordinal marker for the completeness bound. -/
set_predicate ColumnNode / columnNode_m (w δ Q T p) in M :=
  ⟪∃ n ∈ w, ∃ s a, Fn0_d(n,w,s) ∧ Fn0_d(n,δ,a) ∧ kpair0_sat_l(p,s,a) ∧
    ∃ b ∈ T, Fn0_d(n,Q,b) ∧ Td_zip_d(s,a,b)⟫

include Z in
private theorem tag_not_transitive {p s a : M.Domain} (pair : KPair_d M p s a)
    (tr : M.TransitiveSet p) : False := by
  obtain ⟨u,v,su,sv,uv⟩ := pair
  have hs := (su s).mpr rfl
  have hsp := tr u ((uv u).mpr (.inl rfl)) s hs
  rcases (uv s).mp hsp with h | h
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) s (h.symm ▸ hs)
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) s (h.symm ▸ (sv s).mpr (.inl rfl))

private theorem image_transitive {w X A Y B j d d' : M.Domain}
    (hw : M.IsOmega w) (emb : Spred_emb_d I w X A Y B j) (tx : M.TransitiveSet X)
    (ty : M.TransitiveSet Y) (dd' : Rd_entry_d d d' j) (td : M.TransitiveSet d) :
    M.TransitiveSet d' := by
  let ψ : Formula 1 1 := .forallMem (.bound 0) (Formula.forallMem .newest (.mem .newest (.bound 2)))
  have move := spred_delta_l I Z hw emb tx ty ψ (by simp -implicitDefEqProofs [ψ,Definitional.Formula.FreeClosed])
    (.forallMem _ (.forallMem _ (.mem ..)))
    ⟨fun _ => d,fun _ => d⟩ ⟨fun _ => d',fun _ => d'⟩ (fun _ => dd')
  simp only [schema_read,ψ,Formula.satisfies_forallMem_iff,Formula.satisfies_mem_iff] at move
  exact move.mp td

/-- Tag the two-column tree together with a disjoint ordinal marker, so
the *tree*-reflecting critical point can be required to exceed an
arbitrarily prescribed η; reflecting the marker alone would not suffice. -/
theorem tree_reflecting_above {w δ X η : M.Domain} (hw : M.IsOmega w)
    (rank : V_d I δ X) (lim : M.IsLimitOrdinal δ) (ηδ : M.mem η δ)
    (woodin : ∀ A, M.MemberSubset A X → ∃ κ, M.mem κ δ ∧ Wd_strong_d I w δ X A κ)
    (Q T : M.Domain) :
    ∃ A κ, M.mem η κ ∧ M.mem κ δ ∧ Wd_strong_d I w δ X A κ ∧
      ∀ p s a, KPair_d M p s a → M.mem p X → (M.mem p A ↔ ColumnNode (M := M) w δ Q T p) := by
  let hZF := Z
  obtain ⟨β,βδ,ηβ⟩ := lim.2.2 η ηδ
  obtain ⟨ν,νδ,βν⟩ := lim.2.2 β βδ
  obtainₛ A,read := ⟪p ∈ X | p ∈ β ∨ ColumnNode(w,δ,Q,T,p)⟫
  obtain ⟨κ,κδ,strong⟩ := woodin A (fun x hx => ((read x).mp hx).1)
  have bo := lim.1.mem βδ
  have notβ : ¬ M.mem β A := by
    intro hβ
    rcases ((read β).mp hβ).2 with irr | ⟨_,_,s,a,_,_,tag,_⟩
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) β irr
    · exact tag_not_transitive Z tag bo.transitive
  obtain ⟨Y,B,j,W,k,ty,_,_,vν,_,emb,crit,νk,hit⟩ := strong ν νδ
  have notlt : ¬ M.mem κ β := by
    intro lt
    have fn : M.IsSetFunctionFromTo I j X Y := by obtain ⟨_,_,_,_,_,_,v⟩ := emb; exact v.1.1
    have βX := ZF.v_ordinal_mem_l I Z rank βδ
    obtain ⟨d,_,move⟩ := fn.2.2 β βX
    have mark (x : M.Domain) : M.mem x β ↔ M.mem x β ∧ M.mem x A :=
      ⟨fun h => ⟨h,(read x).mpr ⟨v_transitive_l I rank β βX x h,.inl h⟩⟩,And.left⟩
    have subset := spred_trace_l I Z hw emb ty move move mark
    have kd := (ed_member_l I Z hw emb (v_transitive_l I rank) ty crit.image move).mp lt
    have βd := image_transitive Z hw emb (v_transitive_l I rank) ty move bo.transitive
      k kd β (crit.ordinal_image.transitive ν νk β βν)
    exact notβ ((hit β (ZF.v_ordinal_mem_l I Z vν βν)).mpr ((subset β).mp βd).2)
  refine ⟨A,κ,?_,κδ,strong,fun p s a tag pX => ?_⟩
  · rcases lim.1.wellOrder.linear.compare η ηδ κ κδ with e | lt | gt
    · exact (notlt ((Z.1.eq_of_same_members η κ e) ▸ ηβ)).elim
    · exact lt
    · exact (notlt (bo.transitive η ηβ κ gt)).elim
  · exact (read p).trans ⟨fun h => h.2.resolve_left (fun pβ => tag_not_transitive Z tag (bo.mem pβ).transitive),
      fun h => ⟨pX,.inr h⟩⟩


/-- A literal branch through the supplied two-column tree, with its
second coordinates bounded by L. No measure witness occurs here. -/
def Through (w L Q T x f : M.Domain) : Prop :=
  Fn0_d w w x ∧ Fn0_d w L f ∧
  ∀ n, M.mem n w → ∃ s a b,
    Fn0_d n w s ∧ M.MemberSubset s x ∧ Fn0_d n L a ∧ M.MemberSubset a f ∧
    M.mem b T ∧ Fn0_d n Q b ∧ Td_zip_d s a b

private theorem zip_into {n D₀ R P Q s v b : M.Domain}
    (cart : M.IsCartesianProduct I Q R P) (fs : Fn0_d n R s) (fv : Fn0_d n P v)
    (fb : Fn0_d n D₀ b) (zz : Td_zip_d s v b) : Fn0_d n Q b := by
  obtain ⟨b',fb',zz'⟩ := td_zip_exists_l Z cart fs fv
  have eq := (fn0_function_l (ZF.modelsKP Z) fb).1.1.eq_of_pairMember_iff Z.1
    (fn0_function_l (ZF.modelsKP Z) fb').1.1 (fun i p => (zz i p).trans (zz' i p).symm)
  exact eq.symm ▸ fb'

private theorem joint_height {δ β L : M.Domain} (limit : M.IsLimitOrdinal δ)
    (βδ : M.mem β δ) (Lδ : M.mem L δ) :
    ∃ ν, M.mem ν δ ∧ M.MemberSubset β ν ∧ M.mem L ν := by
  obtain ⟨L',ld,ll⟩ := limit.2.2 L Lδ
  rcases limit.1.wellOrder.linear.compare β βδ L' ld with eq | left | right
  · exact ⟨L',ld,fun a ha => (eq a).mp ha,ll⟩
  · exact ⟨L',ld,(limit.1.mem ld).transitive β left,ll⟩
  · exact ⟨β,βδ,fun _ h => h,(limit.1.mem βδ).transitive L' right L ll⟩

/-- Exact finite-prefix measure selected by one fixed height table. -/
set_predicate Selected / selected_m (L f F N) in M :=
  ⟪∀ n U, rd_entry0_sat_l(n,U,N) →
      ∃ a, Fn0_d(n,L,a) ∧ a ⊆ f ∧ rd_entry0_sat_l(a,U,F)⟫

/-- A tower witness with its actual tree sections and common threads. -/
def GoodTower (w κ Q T pool x N : M.Domain) : Prop :=
  Fn0_d w pool N ∧ (∀ n, M.mem n w → ∃ E, Td_section_test_d w κ Q T x N n E) ∧
    Td_coherent_tower_d κ N ∧ JointlyComplete (M := M) w κ N

/-- Strengthening required by the stationary-tower step: the single
measure-selection graph for L is chosen *before* either branch column. -/
theorem woodin_uniform_branch_pool {δ η w Q T : M.Domain}
    (wd : Woodin_d I δ) (hw : M.IsOmega w) (ηδ : M.mem η δ)
    (upper : M.IsCartesianProduct I Q w δ) :
    ∃ κ pool, M.mem η κ ∧ M.mem κ δ ∧ CompletePool (M := M) w κ pool ∧
      ∀ Q₀ F₀, M.IsCartesianProduct I Q₀ w κ → Fseq_space_d I w Q₀ F₀ →
        ∃ T₀, (∀ b, M.mem b T₀ ↔ M.mem b F₀ ∧ M.mem b T) ∧
          ∀ L, M.mem w L → M.mem L δ → ∃ F, (∀ a U, Rd_entry_d a U F → M.mem U pool) ∧
            (∀ a U V, Rd_entry_d a U F → Rd_entry_d a V F → U = V) ∧
            ∀ x f, Through (M := M) w L Q T x f →
              ∃ N, GoodTower (M := M) w κ Q₀ T₀ pool x N ∧ Selected (M := M) L f F N := by
  let K := ZF.modelsKP Z
  obtain ⟨w',X,hw',wδ',reg,_,rank,woodin⟩ := wd
  have weq := hw'.eq_l Z.1 hw
  subst w'
  obtain ⟨cof,reg'⟩ := reg.2.1
  have lim := reg'.1
  have tx := v_transitive_l I rank
  have wX := ZF.v_ordinal_mem_l I Z rank wδ'
  obtain ⟨A,κ,ηκ,κδ,strong,codes⟩ := tree_reflecting_above Z hw rank lim ηδ woodin Q T
  obtain ⟨pool,good⟩ := complete_pool_exists Z hw κ
  refine ⟨κ,pool,ηκ,κδ,good,fun Q₀ F₀ lower smallWords => ?_⟩
  obtainₛ T₀,low := ⟪b ∈ F₀ | b ∈ T⟫
  refine ⟨T₀,low,fun L wL Lδ => ?_⟩
  have LX := ZF.v_ordinal_mem_l I Z rank Lδ
  obtain ⟨Sw,realWords⟩ := ZF.fseq_space_exists_l I Z hw w
  obtain ⟨S,space⟩ := ZF.fseq_space_exists_l I Z hw L
  obtainₛ G,allF := ⟪w ⟶ L⟫ using I
  obtainₛ P,prod := ⟪Sw × S⟫ using I
  have swX := ZF.v_fseq_mem_l I Z rank lim hw wX wX realWords
  have sX := ZF.v_fseq_mem_l I Z rank lim hw wX LX space
  have gX := ZF.v_function_space_mem_l I Z rank lim LX ((lim.1.mem Lδ).transitive.memberSubset wL) allF
  have pX := ZF.v_product_mem_l I Z rank lim swX sX prod
  obtain ⟨β,V,βδ,vβ,inside⟩ := ZF.v_list_bound_l I Z rank lim [S,G,P]
    (fun y hy => by simp only [List.mem_cons,List.not_mem_nil,or_false] at hy; rcases hy with rfl | rfl | rfl <;> assumption)
  obtain ⟨ν,νδ,βν,Lν⟩ := joint_height lim βδ Lδ
  obtain ⟨Y,B,j,W,k,ty,_,_,rν,cover,emb,crit,νk,agree⟩ := strong ν νδ
  have vW := ZF.v_mono_l I Z vβ rν βν
  have S_W := vW S (inside S (by simp))
  have G_W := vW G (inside G (by simp))
  have P_W := vW P (inside P (by simp))
  have tw := v_transitive_l I rν
  have sY : M.MemberSubset S Y := fun a aS => cover a (tw S S_W a aS)
  have Lk := crit.ordinal_image.transitive L (crit.ordinal_image.transitive ν νk L Lν)
  obtain ⟨F,family⟩ := es_family_exists_l I Z hw space j κ
  obtain ⟨U₀,ran⟩ := ZF.exists_range_of_setFunction Z I family.1 family.2.1
  have subset : M.MemberSubset U₀ pool := by
    intro U ur
    obtain ⟨a,aU⟩ := (ran U).mp ur
    obtain ⟨n,D,fa,ws,_,ul,cp⟩ := es_family_ultra_l I Z hw rank lim emb ty crit Lk space sY family aU
    obtain ⟨m,mw,fma⟩ := (space a).mp ((family.2.2 a U).mp aU).1
    have nm := fa.domain_eq_l Z.1 (fn0_of_function_l K fma)
    exact (good U).mpr ⟨n,D,nm.symm ▸ mw,ws,ul,cp⟩
  refine ⟨F,fun a U ha => subset U ((ran U).mpr ⟨a,ha⟩),family.1.2,fun x f path => ?_⟩
  obtain ⟨fx,ff,branch⟩ := path
  obtain ⟨N,tower,rows,coh,joint⟩ :=
    tower_along_branch Z hw rank lim emb ty crit Lk space sY allF (cover _ G_W) family ran ff
  refine ⟨N,⟨tower.mono_target_l subset,fun n nw => ?_,coh,joint⟩,
    fun n U nU => ((rows n U).mp nU).2⟩
  obtain ⟨s,a,b,fs,sx,fa,af,bT,fb,zip⟩ := branch n nw
  obtain ⟨U,aU⟩ := (family.2.1 a).mp ((space a).mpr ⟨n,nw,fn0_function_l K fa⟩)
  have nU := (rows n U).mpr ⟨nw,a,fa,af,aU⟩
  obtain ⟨t,tag⟩ := I.total s a
  have tW := tw P P_W t ((prod t).mpr ⟨s,(realWords s).mpr ⟨n,nw,fn0_function_l K fs⟩,
    a,(space a).mpr ⟨n,nw,fn0_function_l K fa⟩,tag⟩)
  have tX := ZF.v_mono_l I Z rν rank (lim.1.transitive.memberSubset νδ) t tW
  have tA := (codes t s a tag tX).mpr
    ⟨n,nw,s,a,fs,fa.mono_target_l (lim.1.transitive.memberSubset Lδ),tag,b,bT,fb,zip⟩
  obtain ⟨D,E,dom,large,sectionEq⟩ := reflecting_section Z hw rank lim emb ty crit Lk space sY family
    nw fs fa aU tag ((agree t tW).mp tA)
  refine ⟨E,U,D,s,nU,large,dom,fs,sx,fun v => (sectionEq v).trans (and_congr_right fun vD => ?_)⟩
  have fv := (dom v).mp vD
  have fδ := fv.mono_target_l (lim.1.transitive.memberSubset κδ)
  constructor
  · rintro ⟨p,pA,pr⟩
    have vX := tx D (ZF.v_function_space_mem_l I Z rank lim crit.source
      (crit.ordinal.transitive n (crit.ordinal.transitive w (ed_critical_omega_l I Z hw emb tx ty crit) n nw))
      ((rq_words_l Z).mp dom)) v vD
    have sn := (realWords s).mpr ⟨n,nw,fn0_function_l K fs⟩
    have px := ZF.v_kpair_mem_l Z lim rank (tx Sw swX s sn) vX pr
    obtain ⟨m,_,s',v',fs',_,pr',q,qT,fq,z⟩ := (codes p s v pr px).mp pA
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr' pr
    have mn := fs'.domain_eq_l Z.1 fs
    subst m
    have fq₀ := zip_into Z lower fs fv fq z
    exact ⟨q,(low q).mpr ⟨(smallWords q).mpr ⟨n,nw,fn0_function_l K fq₀⟩,qT⟩,fq₀,z⟩
  · rintro ⟨q,qT₀,fq₀,z⟩
    have fq := zip_into Z upper fs fδ fq₀ z
    obtain ⟨p,pr⟩ := I.total s v
    have vX := tx D (ZF.v_function_space_mem_l I Z rank lim crit.source
      (crit.ordinal.transitive n (crit.ordinal.transitive w (ed_critical_omega_l I Z hw emb tx ty crit) n nw))
      ((rq_words_l Z).mp dom)) v vD
    have px := ZF.v_kpair_mem_l Z lim rank (tx Sw swX s ((realWords s).mpr ⟨n,nw,fn0_function_l K fs⟩)) vX pr
    exact ⟨p,(codes p s v pr px).mpr ⟨n,nw,s,v,fs,fδ,pr,q,((low q).mp qT₀).2,fq,z⟩,pr⟩


/-- Ground, bounded-rank portion of Steel 3.1. The only large-cardinal
input here is Woodin; the tree itself need not be a member of Vδ. One
critical point above η and one actual pool work for *every* bounded
branch. The finite-coordinate tree is genuinely restricted to κ.
Countability of the universal pool is NOT asserted. -/
theorem woodin_bounded_branch_pool {δ η w Q T : M.Domain}
    (wd : Woodin_d I δ) (hw : M.IsOmega w) (ηδ : M.mem η δ)
    (upper : M.IsCartesianProduct I Q w δ) :
    ∃ κ pool, M.mem η κ ∧ M.mem κ δ ∧ CompletePool (M := M) w κ pool ∧
      ∀ Q₀ F₀, M.IsCartesianProduct I Q₀ w κ → Fseq_space_d I w Q₀ F₀ →
        ∃ T₀, (∀ b, M.mem b T₀ ↔ M.mem b F₀ ∧ M.mem b T) ∧
          ∀ L, M.mem w L → M.mem L δ → ∀ x f, Through (M := M) w L Q T x f →
            Td_measured_projection_d w κ Q₀ T₀ pool x := by
  obtain ⟨κ,pool,large,small,measures,each⟩ := woodin_uniform_branch_pool Z wd hw ηδ upper (T := T)
  refine ⟨κ,pool,large,small,measures,fun Q₀ F₀ prod ws => ?_⟩
  obtain ⟨T₀,cut,branch⟩ := each Q₀ F₀ prod ws
  refine ⟨T₀,cut,fun L wL Lδ x f path => ?_⟩
  obtain ⟨_,_,_,rows⟩ := branch L wL Lδ
  obtain ⟨N,good,_⟩ := rows x f path
  exact ⟨N,good⟩

/-- Recover a bounded second column from the ordinary, one-column
projection predicate. Regularity bounds the *actual* range; the
restriction/zip equations work also at nonstandard internal lengths. -/
theorem bounded_columns_of_projection {w δ Q F T x : M.Domain}
    (hw : M.IsOmega w) (wδ : M.mem w δ) (reg : M.IsRegularCardinal I δ)
    (pair : M.IsCartesianProduct I Q w δ) (space : Fseq_space_d I w Q F)
    (proj : Tp_projection_d I w w Q F T x) :
    ∃ L f, M.mem w L ∧ M.mem L δ ∧ Through (M := M) w L Q T x f := by
  let K := ZF.modelsKP Z
  obtain ⟨q,fq,branch,fx,left⟩ := proj
  obtain ⟨f,ff,right⟩ := tp_right_l I Z pair fq
  obtain ⟨ran,rr⟩ := ZF.exists_range_of_setFunction Z I ff.1 ff.2.1
  obtain ⟨α,αδ,bound⟩ := (reg.range_bounded_of_domain_mem Z I wδ ff rr).exists_bound
  obtain ⟨β,βδ,αβ⟩ := reg.isLimitOrdinal.2.2 α αδ
  obtain ⟨L,Lδ,βL,wL⟩ := joint_height reg.isLimitOrdinal βδ wδ
  have fL : M.IsSetFunctionFromTo I f w L := by
    refine ⟨ff.1,ff.2.1,fun i iw => ?_⟩
    obtain ⟨y,_,iy⟩ := ff.2.2 i iw
    have yβ : M.mem y β := (bound y ((rr y).mpr ⟨i,iy⟩)).elim (fun eq => eq ▸ αβ)
      (fun h => (reg.isCardinal.1.mem βδ).transitive α αβ y h)
    exact ⟨y,βL y yβ,iy⟩
  have both : Td_zip_d x f q := by
    intro i p
    constructor
    · intro ip
      obtain ⟨r,_,a,_,tag⟩ := (pair p).mp (fq.output_mem_of_pairMember ip)
      exact ⟨r,a,(left i r).mpr ⟨p,a,ip,tag⟩,(right i a).mpr ⟨p,r,ip,tag⟩,tag⟩
    · rintro ⟨r,a,ir,ia,tag⟩
      obtain ⟨b,bQ,ib⟩ := fq.2.2 i (fx.input_mem_of_pairMember ir)
      obtain ⟨s,_,v,_,tag'⟩ := (pair b).mp bQ
      obtain rfl := fx.1.2 i s r ((left i s).mpr ⟨b,v,ib,tag'⟩) ir
      obtain rfl := ff.1.2 i v a ((right i v).mpr ⟨b,s,ib,tag'⟩) ia
      exact kpair_unique_l M Z.1 tag' tag ▸ ib
  refine ⟨L,f,wL,Lδ,fn0_of_function_l K fx,fn0_of_function_l K fL,fun n nw => ?_⟩
  obtain ⟨b,bT,cut⟩ := (tree_branch_l I Z hw space fq).mp branch n nw
  obtain ⟨s,sc⟩ := ZF.exists_restriction Z I x n
  obtain ⟨a,ac⟩ := ZF.exists_restriction Z I f n
  have small := (hw.isOrdinal K).transitive.memberSubset nw
  have fs := sc.isSetFunctionFromTo fx small
  have fa := ac.isSetFunctionFromTo fL small
  exact ⟨s,a,b,fn0_of_function_l K fs,(ds_restrict_iff_l I fs fx.1).mp sc,
    fn0_of_function_l K fa,(ds_restrict_iff_l I fa fL.1).mp ac,bT,
    fn0_of_function_l K (cut.isSetFunctionFromTo fq small),both.restrict_l Z sc ac cut⟩

/-- The local projection on ω×δ is *exactly* the measured projection
on its κ-truncation for one common, not a priori countable pool.
No absolute-complementation or general weak-homogeneity assertion
for arbitrary height or forcing is built into the statement. -/
theorem woodin_ground_projection_pool (C : M.Models ZFC) {δ η w Q F T : M.Domain}
    (wd : Woodin_d I δ) (hw : M.IsOmega w) (ηδ : M.mem η δ)
    (upper : M.IsCartesianProduct I Q w δ) (space : Fseq_space_d I w Q F) :
    ∃ κ pool Q₀ F₀ T₀, M.mem η κ ∧ M.mem κ δ ∧ CompletePool (M := M) w κ pool ∧
      M.IsCartesianProduct I Q₀ w κ ∧ Fseq_space_d I w Q₀ F₀ ∧
      (∀ b, M.mem b T₀ ↔ M.mem b F₀ ∧ M.mem b T) ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d I w w Q F T x ↔ Td_measured_projection_d w κ Q₀ T₀ pool x) := by
  obtain ⟨κ,pool,big,small,good,each⟩ := woodin_bounded_branch_pool Z wd hw ηδ upper
  obtain ⟨w',_,hw',wδ',reg,_,_,_⟩ := wd
  have ww := hw'.eq_l Z.1 hw
  subst w'
  obtainₛ Q₀,low := ⟪w × κ⟫ using I
  obtain ⟨F₀,words⟩ := ZF.fseq_space_exists_l I Z hw Q₀
  obtain ⟨T₀,cut,forward⟩ := each Q₀ F₀ low words
  refine ⟨κ,pool,Q₀,F₀,T₀,big,small,good,low,words,cut,fun x fx => ⟨fun p => ?_,fun p => ?_⟩⟩
  · obtain ⟨L,f,wL,Lδ,through⟩ := bounded_columns_of_projection Z hw wδ' reg upper space p
    exact forward L wL Lδ x f through
  · obtain ⟨q,fq,br,proj⟩ := p.branch_l (ZFC.models_zf_l C) C hw low words fx
    have inc : M.MemberSubset Q₀ Q := by
      intro p hp
      obtain ⟨s,sw,a,aκ,tag⟩ := (low p).mp hp
      exact (upper p).mpr ⟨s,sw,a,reg.isCardinal.1.transitive κ small a aκ,tag⟩
    have fqh := fq.mono_target_l I inc
    refine ⟨q,fqh,(tree_branch_l I Z hw space fqh).mpr (fun n nw => ?_),proj⟩
    obtain ⟨t,tT,rt⟩ := (tree_branch_l I Z hw words fq).mp br n nw
    exact ⟨t,((cut t).mp tT).2,rt⟩

end UltimateL.Intro.WeakCollapse.ReflectingMeasures
