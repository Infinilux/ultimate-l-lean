import UltimateL_Woodin44MSMinimumLabels
import UltimateL_WoodinHCChartLeastStep

/-! The actual MS finite-check tree: fixed full paired branches
correspond pointwise to full label solutions, not merely existential
projection. Thus the original lex-leftmost coordinates are exactly
the simultaneous minima of the fixed chart constraints. -/
namespace UltimateL.Woodin44.MSCandidate
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

include Z in
private theorem ms_stage {w a b : M.Domain} (hw : M.IsOmega w)
    (aw : M.mem a w) (bw : M.mem b w) : ∃ k, M.mem k w ∧ M.mem a k ∧ M.mem b k := by
  rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem aw) ((hw.isOrdinal K).mem bw) with eq|ab|ba
  · subst a
    obtain ⟨k,s,kw⟩ := hw.1.2 b bw
    exact ⟨k,kw,s.predecessor_mem,s.predecessor_mem⟩
  · obtain ⟨k,s,kw⟩ := hw.1.2 b bw
    exact ⟨k,kw,(s a).mpr (.inl ab),s.predecessor_mem⟩
  · obtain ⟨k,s,kw⟩ := hw.1.2 a aw
    exact ⟨k,kw,s.predecessor_mem,(s b).mpr (.inl ba)⟩

include Z in
theorem ms_zip_branch_exact {w P Q T Pool e θ J Λ Y H S x f b : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w Y H)
    (nodes : ∀ k, M.mem k S ↔ M.mem k H ∧ Rq_complement_node_d w P Q T Pool e θ J Λ k)
    (xf : Fn0_d w w x) (ff : Fn0_d w Λ f) (bf : M.IsSetFunctionFromTo I b w Y)
    (zip : Td_zip_d x f b) :
    Branch_d H S b ↔ MSSolution w P Q T Pool e θ J Λ x f := by
  have ow := hw.isOrdinal K
  constructor
  · intro br
    have stage k (kw : M.mem k w) : ∃ s g, M.IsSetFunctionFromTo I s k w ∧
        M.IsRestrictionOf I s x k ∧ M.IsRestrictionOf I g f k ∧
        Rq_checks_d w P Q T Pool e θ J k s g := by
      obtain ⟨p,pr,cut⟩ := (tree_branch_l I Z hw space bf).mp br k kw
      obtain ⟨_,l,lw,s,g,fs,fs',pair',checks⟩ := (nodes p).mp pr
      have pf := cut.isSetFunctionFromTo bf (ow.transitive.memberSubset kw)
      have eq := pair'.length_l Z fs fs' (fn0_of_function_l K pf)
      subst l
      have ⟨sx,gf⟩ := (pair'.subset_l Z fs fs' (fn0_of_function_l K pf) zip).mp
        ((ds_restrict_iff_l I pf bf.1).mp cut)
      have sf := fn0_function_l K fs
      exact ⟨s,g,sf,(ds_restrict_iff_l I sf (fn0_function_l K xf).1).mpr sx,
        (ds_restrict_iff_l I (fn0_function_l K fs') (fn0_function_l K ff).1).mpr gf,checks⟩
    have xfn := (fn0_function_l K xf).1
    have lower {k s t n U i} (kw : M.mem k w) (sf : M.IsSetFunctionFromTo I s k w)
        (cut : M.IsRestrictionOf I s x k) (r : Rq_ready_d w P Q T Pool e w x t n U i)
        (ik : M.mem i k)
        (length : ∀ l, Fn0_d l Pool t → M.mem l k) : Rq_ready_d w P Q T Pool e k s t n U i := by
      obtain ⟨_,ti,l,_,b,ft,nU,c⟩ := r
      exact (rq_ready_cut_l Z (ow.mem kw) xfn sf cut).mpr ⟨ik,ti,l,length l ft,b,ft,nU,c⟩
    refine ⟨ff,?_,?_⟩
    · intro t n U i r a ia
      have ⟨iw,_,l,lw,_,ft,_,_⟩ := r
      obtain ⟨k,kw,ik,lk⟩ := ms_stage Z hw iw lw
      obtain ⟨s,g,sf,sc,gc,checks⟩ := stage k kw
      have length l' (ft' : Fn0_d l' Pool t) :=
        (fn0_function_l K ft).2.1.eq Z.1 (fn0_function_l K ft').2.1 ▸ lk
      exact checks.1 t n U i (lower kw sf sc r ik length) a ((gc.2 i a).mpr ⟨ik,ia⟩)
    · intro t t' n m U V i j r r' d tt a a' ia ja
      have ⟨iw,_,l,lw,_,ft,_,_⟩ := r
      have ⟨jw,_,l',lw',_,ft',_,_⟩ := r'
      obtain ⟨k,kw,ik,lk⟩ := ms_stage Z hw iw lw
      obtain ⟨k',kw',jk',lk'⟩ := ms_stage Z hw jw lw'
      obtain ⟨h,hw',kh,kh'⟩ := ms_stage Z hw kw kw'
      have sub := (ow.mem hw').transitive.memberSubset kh
      have sub' := (ow.mem hw').transitive.memberSubset kh'
      obtain ⟨s,g,sf,sc,gc,checks⟩ := stage h hw'
      have length u (fu : Fn0_d u Pool t) :=
        (fn0_function_l K ft).2.1.eq Z.1 (fn0_function_l K fu).2.1 ▸ sub l lk
      have length' u (fu : Fn0_d u Pool t') :=
        (fn0_function_l K ft').2.1.eq Z.1 (fn0_function_l K fu).2.1 ▸ sub' l' lk'
      exact checks.2 t t' n m U V i j (lower hw' sf sc r (sub i ik) length)
        (lower hw' sf sc r' (sub' j jk') length') d tt a a'
        ((gc.2 i a).mpr ⟨sub i ik,ia⟩) ((gc.2 j a').mpr ⟨sub' j jk',ja⟩)
  · rintro ⟨_,checks⟩
    apply (tree_branch_l I Z hw space bf).mpr
    intro k kw
    have sub := ow.transitive.memberSubset kw
    obtainₛ p, pc := ⟪b ↾ k⟫ using I
    obtainₛ s, sc := ⟪x ↾ k⟫ using I
    obtainₛ g, gc := ⟪f ↾ k⟫ using I
    have xfn := fn0_function_l K xf
    have sf := sc.isSetFunctionFromTo xfn sub
    have gf := gc.isSetFunctionFromTo (fn0_function_l K ff) sub
    exact ⟨p,(nodes p).mpr ⟨(space p).mpr ⟨k,kw,pc.isSetFunctionFromTo bf sub⟩,
      k,kw,s,g,fn0_of_function_l K sf,fn0_of_function_l K gf,zip.restrict_l Z sc gc pc,
      checks.restrict_l Z (ow.mem kw) sub xfn.1 sf sc gc⟩,pc⟩

include Z in
private theorem ms_zip_left {w Λ x f b : M.Domain} (zip : Td_zip_d x f b)
    (fx : Fn0_d w w x) (ff : Fn0_d w Λ f) :
    M.IsLeftFunctionProjection I x b w w := by
  refine ⟨fn0_function_l K fx,fun i a => ⟨?_,?_⟩⟩
  · intro ia
    obtain ⟨u,_,iu⟩ := ff.2.1 i (fx.bound_l ia).1
    obtain ⟨p,pr⟩ := I.total a u
    exact ⟨p,u,(zip i p).mpr ⟨a,u,ia,iu,pr⟩,pr⟩
  · rintro ⟨p,u,ip,pr⟩
    obtain ⟨a',u',ia,_,pr'⟩ := (zip i p).mp ip
    exact (I.injective pr' pr).1 ▸ ia

include Z in
theorem ms_paired_branch_labels {w P Q T Pool e θ J Λ Y H S x b : M.Domain}
    (hw : M.IsOmega w) (pair : M.IsCartesianProduct I Y w Λ)
    (space : Fseq_space_d I w Y H)
    (nodes : ∀ k, M.mem k S ↔ M.mem k H ∧ Rq_complement_node_d w P Q T Pool e θ J Λ k)
    (path : GhChartBranch Z w Y H S x b) :
    ∃ f, MSSolution w P Q T Pool e θ J Λ x f ∧ Td_zip_d x f b := by
  obtain ⟨i,j,fi,fj,read⟩ := cl_pair_maps_l Z pair
  obtain ⟨y,yf,ry⟩ := ZF.fseq_compose_l I Z fi path.1
  obtain ⟨f,ff,rf⟩ := ZF.fseq_compose_l I Z fj path.1
  have fy := fn0_of_function_l K yf
  have fg := fn0_of_function_l K ff
  have zip := td_zip_of_recode_l Z pair fi fj read path.1 ry rf
  have yp := ms_zip_left Z zip fy fg
  have eq := yf.1.1.eq_of_pairMember_iff Z.1 path.2.2.1.1.1
    (fun i a => (yp.2 i a).trans (path.2.2.2 i a).symm)
  subst y
  exact ⟨f,(ms_zip_branch_exact Z hw space nodes (fn0_of_function_l K path.2.2.1) fg path.1 zip).mp path.2.1,zip⟩

/-- The actual old MS leftmost ordinal coordinate equals the minimum
of all full solutions of the actual fixed chart constraints. -/
theorem actual_ms_leftmost_coordinates {w P Q T Pool e θ C J Λ Y H S x p : M.Domain}
    (hw : M.IsOmega w) (ord : M.IsOrdinal Λ) (pair : M.IsCartesianProduct I Y w Λ)
    (space : Fseq_space_d I w Y H)
    (nodes : ∀ k, M.mem k S ↔ M.mem k H ∧ Rq_complement_node_d w P Q T Pool e θ J Λ k)
    (charts : Rq_pool_quotients_d Z w P θ Pool C J)
    (left : GhChartLeftmost Z w Y H S x p) :
    ∃ f, MSSolution w P Q T Pool e θ J Λ x f ∧ Td_zip_d x f p ∧
      ∀ i a, Rd_entry_d i a f → MSMinimumAt w P Q T Pool e θ J Λ x i a := by
  obtain ⟨f,sol,_⟩ := ms_paired_branch_labels Z hw pair space nodes left.1
  obtain ⟨g,gsol,min⟩ := actual_ms_coordinate_minimum Z charts ord ⟨f,sol⟩
  have xf := fn0_of_function_l K left.1.2.2.1
  obtain ⟨b,bf,zip⟩ := td_zip_exists_l Z pair xf gsol.1
  have branch : GhChartBranch Z w Y H S x b :=
    ⟨fn0_function_l K bf,(ms_zip_branch_exact Z hw space nodes xf gsol.1 (fn0_function_l K bf) zip).mpr gsol,
      ms_zip_left Z zip xf gsol.1⟩
  have least : GhChartLeftmost Z w Y H S x b := by
    refine ⟨branch,?_⟩
    intro i iw d u α iu ua q qb _ v β iv va lt
    obtain ⟨h,hs,qzip⟩ := ms_paired_branch_labels Z hw pair space nodes qb
    obtain ⟨_,α₀,_,ia₀,ua₀⟩ := (zip i u).mp iu
    obtain ⟨_,β₀,_,ib₀,va₀⟩ := (qzip i v).mp iv
    have ea := (I.injective ua₀ ua).2
    have eb := (I.injective va₀ va).2
    exact (min i α (ea ▸ ia₀)).2 β lt ⟨h,hs,eb ▸ ib₀⟩
  have eq := gh_chart_leftmost_unique Z hw ord pair least left
  exact ⟨g,gsol,eq ▸ zip,min⟩

#print axioms ms_zip_branch_exact
#print axioms actual_ms_leftmost_coordinates
end UltimateL.Woodin44.MSCandidate
