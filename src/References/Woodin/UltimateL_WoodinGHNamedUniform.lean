import UltimateL_WoodinGHNamedMinimum

/-! Uniformize all lower source names at one HC challenge. At the
remaining y-positive existential, all witnesses are outside the image of
the original x value set for that same square. This does not exclude their
belonging to the (larger) whole intermediate x-copy. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {H w B C T Y q x y α e V R E m F s A : M.Domain}
local_alias "Off" => GhNamedOffer Z H w B C T Y q x y α e V E m F
local_alias "Yes" => GhNamedYes Z H w B C T Y q x y α e V E m F
local_alias "Bad" => GhNamedBad Z H w B C T Y q x y α e V R E m F

def GhNamedUniform (H w B C T Y q x y α e V R E m F s A : M.Domain) : Prop :=
  ∀ l b, M.mem l s → M.mem b E → ∀ N K₁ f W P U' D' YK b',
    Off A b N K₁ f W P U' D' YK b' → (Ssat_d J V R E F m l b ↔ Ssat_d J U' YK D' F m l b')

private theorem down {a b N K₁ f W P U' D' YK b' : M.Domain} (aA : M.mem a A)
    (off : Off A b N K₁ f W P U' D' YK b') : Off a b N K₁ f W P U' D' YK b' := by
  obtain ⟨an,bb,back,L,square⟩ := off
  have tn := square.2.2.2.2.1.1
  exact ⟨tn A an a aA,bb,back,L,square⟩

set_option maxHeartbeats 7800000 in
theorem gh_named_uniform (hw : M.IsOmega w) (dc : Dc_d J w)
    (hc : ∀ a, M.mem a H ↔ Kh_counted_d w a)
    (ss : M.CardinalLessOrEqual J s w) (es : M.CardinalLessOrEqual J E w)
    (low : ∀ j h, M.mem j s → ¬Bad j h) :
    ∃ A, M.mem A H ∧ GhNamedUniform Z H w B C T Y q x y α e V R E m F s A := by
  classical
  apply Classical.byContradiction
  intro none
  have dif a (ah : M.mem a H) : ∃ l b N K₁ f W P U' D' YK b', M.mem l s ∧ M.mem b E ∧
      Off a b N K₁ f W P U' D' YK b' ∧ ¬(Ssat_d J V R E F m l b ↔ Ssat_d J U' YK D' F m l b') := by
    apply Classical.byContradiction
    intro no
    exact none ⟨a,ah,fun l b ls be N K₁ f W P U' D' YK b' off => Classical.byContradiction
      (fun d => no ⟨l,b,N,K₁,f,W,P,U',D',YK,b',ls,be,off,d⟩)⟩
  obtainₛ P₀,prod := ⟪s × E⟫ using J
  have sz := ZF.countable_product_l J Z hw ss es prod
  obtainₛ X,cup := ⟪P₀ ∪ H⟫
  obtainₛ K₀,_rel,edge := ⟪p,A ∈ X | p ∈ P₀ ∧ A ∈ H ∧ Formula.satisfies_isTransitive_iff(A) ∧
    ∃ l b, kpair0_sat_l(p,l,b) ∧ ∃ N K₁ f W P U' D' YK b',
      GhNamedOffer(H,w,B,C,T,Y,q,x,y,α,e,V,E,m,F,A,b,N,K₁,f,W,P,U',D',YK,b') ∧
      ¬(Ssat_d(V,R,E,F,m,l,b) ↔ Ssat_d(U',YK,D',F,m,l,b'))⟫ using J
  obtain ⟨p,pp,all⟩ := gh_cofinal_hc_label Z hw dc hc sz (L:=K₀)
    (fun p A h => ((edge p A).mp h).2.2.2.2.1) (by
      intro a ah
      obtain ⟨A,ta,sa,aA,_⟩ := gh_hull_support Z hw ((hc a).mp ah) ((hc a).mp ah)
      have aH := (hc A).mpr (gh_counted_subset Z hw ta sa (fun _ => id))
      obtain ⟨l,b,N,K₁,f,W,P,U',D',YK,b',ls,be,off,d⟩ := dif A aH
      obtain ⟨p,pair⟩ := J.total l b
      have pp := (prod p).mpr ⟨l,ls,b,be,pair⟩
      exact ⟨p,A,pp,(edge p A).mpr ⟨(cup p).mpr (.inl pp),(cup A).mpr (.inr aH),
        pp,aH,ta,l,b,pair,N,K₁,f,W,P,U',D',YK,b',off,d⟩,aA⟩)
  obtain ⟨l,ls,b,be,pair⟩ := (prod p).mp pp
  have recur a (ah : M.mem a H) : ∃ N K₁ f W P U' D' YK b', Off a b N K₁ f W P U' D' YK b' ∧
      ¬(Ssat_d J V R E F m l b ↔ Ssat_d J U' YK D' F m l b') := by
    obtain ⟨A,hp,aA⟩ := all a ah
    obtain ⟨_,_,_,_,_,l',b0,pr,N,K₁,f,W,P,U',D',YK,b',off,d⟩ := (edge p A).mp hp
    obtain ⟨rfl,rfl⟩ := J.injective pair pr
    exact ⟨N,K₁,f,W,P,U',D',YK,b',down Z aA off,d⟩
  apply low l b ls
  refine ⟨be,?_⟩
  by_cases old : Ssat_d J V R E F m l b
  · refine .inl ⟨old,fun a ah => ?_⟩
    obtain ⟨N,K₁,f,W,P,U',D',YK,b',off,d⟩ := recur a ah
    exact ⟨N,K₁,f,W,P,U',D',YK,b',off,fun ok => d (iff_of_true old ok)⟩
  refine .inr ⟨old,fun a ah => ?_⟩
  obtain ⟨N,K₁,f,W,P,U',D',YK,b',off,d⟩ := recur a ah
  exact ⟨N,K₁,f,W,P,U',D',YK,b',off,Classical.byContradiction fun no => d (iff_of_false old no)⟩

set_option maxHeartbeats 5200000 in
theorem gh_named_witness_outside {b inst i l N K₁ f W P U' D' YK b' t h c G : M.Domain}
    (hw : M.IsOmega w) (rc : Rd_closed_d C) (tb : M.TransitiveSet B) (wb : M.mem w B)
    (src : GhHoldTable Z C w V E m F c R G) (be : M.mem b E) (rd : Rd_entry_d s inst F)
    (op : Sop_d J 3 inst i l) (iw : M.mem i w) (ls : M.mem l s)
    (reject : ¬Ssat_d J V R E F m s b)
    (uniform : GhNamedUniform Z H w B C T Y q x y α e V R E m F s A)
    (off : Off A b N K₁ f W P U' D' YK b') (put : Senv_update_d J b' i t h)
    (accept : Ssat_d J U' YK D' F m l h) :
    ∀ z, M.mem z V → ¬Rd_entry_d z t f := by
  intro z zv zt
  obtain ⟨an,bb,back,L,square⟩ := off
  have saved := square
  obtain ⟨_,_,_,map,up,_,_,rn,_⟩ := square
  obtain ⟨wc,vc,es,pr,_,ev⟩ := gh_hold_contents Z src
  have stable := gh_move_stable Z map.1 rc wc vc es
  obtain ⟨b₀,write,_⟩ := senv_update_exists_l J Z (stable b be).1 iw zv
  have e₀ := (stable b be).2 i iw z zv b₀ write
  obtain ⟨b₁,_,im⟩ := (gh_echo_elem_inj Z (show GhEchoElem Z w C N f from map.2.2.2.2)).1.2.2 b₀
    (map.1 E es.1 b₀ e₀)
  have new := (gh_hold_update Z hw map rc up.1 rn bb (map.2.2.2.1 i (tb w wb i iw)) zt im).mp write
  obtain rfl := senv_update_unique_l J Z.1 new put
  have resp := (uniform l b₀ ls e₀ N K₁ f W P U' D' YK b₁ ⟨an,im,back,L,saved⟩).mpr accept
  exact reject ((ssat_exists_l J Z pr ev rd op be).mpr ⟨z,b₀,zv,write,resp⟩)

set_option maxHeartbeats 5100000 in
theorem gh_named_uniform_replies {b inst i l c G : M.Domain}
    (hw : M.IsOmega w) (hc : ∀ a, M.mem a H ↔ Kh_counted_d w a) (aH : M.mem A H)
    (rc : Rd_closed_d C) (tb : M.TransitiveSet B) (wb : M.mem w B)
    (src : GhHoldTable Z C w V E m F c R G) (be : M.mem b E) (rd : Rd_entry_d s inst F)
    (op : Sop_d J 3 inst i l) (iw : M.mem i w) (ls : M.mem l s)
    (reject : ¬Ssat_d J V R E F m s b) (again : Yes s b)
    (uniform : GhNamedUniform Z H w B C T Y q x y α e V R E m F s A)
    {goal : M.Domain} (small : Kh_counted_d w goal) :
    ∃ N K₁ f W P U' D' YK b', M.mem goal N ∧ Off A b N K₁ f W P U' D' YK b' ∧
      Ssat_d J U' YK D' F m s b' ∧
      (∃ t h, M.mem t U' ∧ Senv_update_d J b' i t h ∧ Ssat_d J U' YK D' F m l h) ∧
      ∀ t h, Senv_update_d J b' i t h → Ssat_d J U' YK D' F m l h →
        ∀ z, M.mem z V → ¬Rd_entry_d z t f := by
  obtain ⟨o,to,so,ao,go⟩ := gh_hull_support Z hw ((hc A).mp aH) small
  have oh := (hc o).mpr (gh_counted_subset Z hw to so (fun _ => id))
  obtain ⟨N,K₁,f,W,P,U',D',YK,b',off,yes⟩ := again o oh
  have control := down Z ao off
  obtain ⟨on,bb,_,_,_,_,_,_,up,_,_,_,_,_,_,_,type,_,pd,_,_,_,ev'⟩ := off
  have bD := pd b' (type b be b' bb)
  exact ⟨N,K₁,f,W,P,U',D',YK,b',up.1 o on goal go,control,yes,
    (ssat_exists_l J Z (gh_hold_contents Z src).2.2.2.1 ev' rd op bD).mp yes,
    fun _ _ put hit => gh_named_witness_outside Z hw rc tb wb src be rd op iw ls reject uniform control put hit⟩

#print axioms gh_named_uniform_replies
#print axioms gh_named_uniform
#print axioms gh_named_witness_outside
end UltimateL.Intro.RankMarker
