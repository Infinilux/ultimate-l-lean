import UltimateL_WoodinGHSlidingHeight
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ : M.Domain}

include Z in
set_option maxHeartbeats 570000 in
/-- Although the full tags require real equality, a single coordinate
of a name selects an old graph for its value, even on default names. -/
theorem gh_sliding_digit
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (zw : M.mem z w)
    (names : GhSlideNames Z w R U H Q)
    (ar : M.mem a R) (zd : Rd_entry_d z d a) (dp : Rd_entry_d d p f)
    (pi : Rd_entry_d p i f) (ig : Rd_entry_d i F Q)
    (atY : GhSlideAt w R f g z Q a y) :
    GhSlidePartial w R f g z i F a y := by
  have rf r (rr : M.mem r R) := fn0_of_function_l K ((real.2 r).mp rr)
  have ff := fn0_function_l K idx.fst
  obtain ⟨k,kw,G,kg,part⟩ := atY
  apply (gh_sliding_partial_iff Z ..).mpr
  rcases (gh_sliding_partial_iff Z ..).mp part with lit|⟨r,rr,ra,u,ur,b,br,ub,zk,by'⟩|deflt
  · exact .inl lit
  · obtain ⟨e,ew,ze⟩ := (rf r rr).2.1 z zw
    obtain ⟨m,mw,zm⟩ := idx.snd.2.1 z zw
    have dw := ((rf a ar).bound_l zd).2
    have de := (ra.2 z zw e ew m mw d dw ze zm zd).1
    obtain rfl := ff.1.2 d _ _ dp de
    obtain ⟨v,vw,zv⟩ := (rf b br).2.1 z zw
    have pk := (ub.2 z zw k kw v vw p ew zk zv ze).1
    obtain rfl := ff.1.2 p _ _ pi pk
    obtain rfl := names.1.1.2 i _ _ ig kg
    exact .inr (.inl ⟨r,rr,ra,u,ur,b,br,ub,zk,by'⟩)
  · exact .inr (.inr deflt)

include Z in
set_option maxHeartbeats 1130000 in
/-- On the clopen piece c(z)=n of a full coded edge graph, there is
a single *old* real set agreeing with that graph. The two graph
indices are f(f(f(n))) and f(f(g(n))). -/
theorem gh_sliding_patch
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (zw : M.mem z w)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β U)
    (ru : M.mem R U) (all : M.MemberSubset R H) (names : GhSlideNames Z w R U H Q)
    (chart : ∀ a y, Rd_entry_d a y D ↔ M.mem a R ∧ GhSlideAt w R f g z Q a y)
    (fn : M.IsSetFunctionFromTo J D R H)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (edge : ∀ a b y t, Rd_entry_d a y D → Rd_entry_d b t D → (Rd_entry_d a b P ↔ M.mem y t))
    (nw : M.mem n w) :
    ∃ Y, M.mem Y U ∧ M.MemberSubset Y R ∧
      ∀ c, M.mem c R → Rd_entry_d z n c → (M.mem c E ↔ M.mem c Y) := by
  obtain ⟨d,dw,nd⟩ := idx.fst.2.1 n nw
  obtain ⟨e,ew,ne⟩ := idx.snd.2.1 n nw
  obtain ⟨p,pw,dp⟩ := idx.fst.2.1 d dw
  obtain ⟨q,qw,eq⟩ := idx.fst.2.1 e ew
  obtain ⟨i,iw,pi⟩ := idx.fst.2.1 p pw
  obtain ⟨j,jw,qj⟩ := idx.fst.2.1 q qw
  obtain ⟨F,_,ig⟩ := names.1.2.2 i iw
  obtain ⟨G,_,jg⟩ := names.1.2.2 j jw
  obtain ⟨Y,yu,law⟩ := gh_sliding_tile Z real idx zw lim trS up ru all names iw jw
  refine ⟨Y,yu,fun c h => ((law c).mp h).1,?_⟩
  intro c cr zn
  rw [law]
  constructor
  · intro ce
    obtain ⟨a,b,af,bf,ab⟩ := gh_unpair_real Z idx (fn0_of_function_l K ((real.2 c).mp cr))
    have ar := (real.2 a).mpr (fn0_function_l K af)
    have br := (real.2 b).mpr (fn0_function_l K bf)
    obtain ⟨d',dw',zd⟩ := af.2.1 z zw
    obtain ⟨e',ew',ze⟩ := bf.2.1 z zw
    obtain ⟨nd',ne'⟩ := ab.2 z zw d' dw' e' ew' n nw zd ze zn
    obtain rfl := (fn0_function_l K idx.fst).1.2 n _ _ nd nd'
    obtain rfl := (fn0_function_l K idx.snd).1.2 n _ _ ne ne'
    obtain ⟨y,yh,ay⟩ := fn.2.2 a ar
    obtain ⟨t,th,bt⟩ := fn.2.2 b br
    have fa := gh_sliding_digit Z real idx zw names ar zd dp pi ig ((chart a y).mp ay).2
    have gb := gh_sliding_digit Z real idx zw names br ze eq qj jg ((chart b t).mp bt).2
    have yt := (edge a b y t ay bt).mp ((read a b).mpr ⟨ar,br,c,ab,ce⟩)
    exact ⟨cr,F,G,ig,jg,a,ar,b,br,y,yh,t,th,ab,fa,gb,yt⟩
  · rintro ⟨_,F',G',if',jg',a,ar,b,br,y,_,t,_,ab,fa,gb,yt⟩
    have ay := (chart a y).mpr ⟨ar,i,iw,F',if',fa⟩
    have bt := (chart b t).mpr ⟨br,j,jw,G',jg',gb⟩
    obtain ⟨_,_,v,cv,ve⟩ := (read a b).mp ((edge a b y t ay bt).mpr yt)
    exact gh_pair_unique Z idx (fn0_of_function_l K ((real.2 a).mp ar))
      (fn0_of_function_l K ((real.2 b).mp br)) cv ab ▸ ve

#print axioms gh_sliding_digit
#print axioms gh_sliding_patch
end UltimateL.Intro.RankMarker
