import UBRelativeDegreeODChoice
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 1500000 in
/-- Every winning strategy with real code c can play against any x
above c in its relative constructibility degree, retaining x's degree. -/
theorem relative_play_split {S w R T E σ c x L H : M.Domain}
    (real : Baire_d J w R) (space : Fseq_space_d J w w T)
    (num : Gs_number_d J w T E) (cr : M.mem c R) (xr : M.mem x R)
    (decode : Gs_decode_d J w T E c σ) (above : RelLe S c x)
    (clock : Turns Z w L H)
    (uniform : ∀ y A (seed : Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,
        v.val=w ∧ l.val=L ∧ h.val=H ∧ Turns W v l h)
    (b : Bool) :
    ∃ r,M.mem r R ∧ RelLe S r x ∧ Gm_follows_d J b w σ r ∧
      Re_d J (if b then H else L) r x := by
  -- Keep the existing public parameter for compatibility.
  have _ := clock
  obtain ⟨A,seed⟩ := seed_exists Z S x
  let U := la_model_zf_l A Z seed.transitive
  let I := kp_pair_l (ZF.modelsKP U)
  let e : FullMap (relativeModel Z A) M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let c' : (relativeModel Z A).Domain := ⟨c,(rel_le_seed Z seed).mp above⟩
  let x' : (relativeModel Z A).Domain := ⟨x,seed.contains_right Z⟩
  obtain ⟨v,l,h,ev,el,eh,tt⟩ := uniform x A seed
  have xc : M.IsSetFunctionFromTo J (e.map x') (e.map v) (e.map v) := by rw [show e.map v=w from ev]; exact (real.2 x).mp xr
  have cc : M.IsSetFunctionFromTo J (e.map c') (e.map v) (e.map v) := by rw [show e.map v=w from ev]; exact (real.2 c).mp cr
  have xf := function_down Z U e xc
  have cf := function_down Z U e cc
  obtain ⟨σ',eq⟩ := strategy_from_real Z U e tt.hw ev space num cf decode
  obtain ⟨F,ff⟩ := ZF.fseq_space_exists_l I U tt.hw v
  have fEq : e.map F=T := Z.1.eq_of_same_members _ _ fun s =>
    ((finite_natural_space_image Z U e tt.hw ff s).trans (ev.symm ▸ space s).symm)
  have sig : M.IsSetFunctionFromTo J (e.map σ') (e.map F) (e.map v) := by rw [eq,fEq,show e.map v=w from ev]; exact decode.1
  have sig' := function_down Z U e sig
  obtain ⟨z,zf,zl,zh⟩ := tt.join xf xf
  obtain ⟨r,rf,follow,opp⟩ := battle U b tt.hw ff sig' zf
  have funr := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full rf
  have rr : M.mem r.val R := (real.2 r.val).mpr (ev ▸ funr)
  have bigfollow := follows_image Z U e tt.hw rf follow
  rw [eq,show e.map v=w from ev] at bigfollow
  refine ⟨r.val,rr,(rel_le_seed Z seed).mpr r.property,bigfollow,?_⟩
  cases b with
  | true =>
    have read : Re_d I h r x' := restrict_by (Z:=U) tt.right.1 rf xf (fun i n a in' ia => by
      obtain ⟨j,ij,ja⟩ := (zh.2 i a).mp ia
      obtain rfl := tt.right.1.1.2 i n j in' ij
      exact opp n (tt.right.1.output_mem_of_pairMember in') (tt.odd i n in') a ja)
    have moved := re_image Z U e tt.right.1 rf read
    rw [show e.map h=H from eh] at moved
    exact moved
  | false =>
    have read : Re_d I l r x' := restrict_by (Z:=U) tt.left.1 rf xf (fun i n a in' ia => by
      obtain ⟨j,ij,ja⟩ := (zl.2 i a).mp ia
      obtain rfl := tt.left.1.1.2 i n j in' ij
      exact opp n (tt.left.1.output_mem_of_pairMember in') (tt.even i n in') a ja)
    have moved := re_image Z U e tt.left.1 rf read
    rw [show e.map l=L from el] at moved
    exact moved

include Z in
theorem clock_reindex_relative {S w r x L H : M.Domain}
    (rf : M.IsSetFunctionFromTo J r w w) (clock : Turns Z w L H)
    (uniform : ∀ y A (seed : Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,
        v.val=w ∧ l.val=L ∧ h.val=H ∧ Turns W v l h)
    (b : Bool) (read : Re_d J (if b then H else L) r x) :
    RelLe S x r := by
  obtain ⟨T,t⟩ := seed_exists Z S r
  obtain ⟨v,l,h,_,el,eh,_⟩ := uniform r T t
  cases b
  · exact rel_le_reindex Z clock.hw rf clock.left.1 read ((rel_le_seed Z t).mpr (el ▸ l.property))
  · exact rel_le_reindex Z clock.hw rf clock.right.1 read ((rel_le_seed Z t).mpr (eh ▸ h.property))

set_predicate RelPositive / relPositive_m (R S B) in M :=
  ⟪∀ c ∈ R, ∃ y ∈ R, y ∈ B ∧ RelLe(S,c,y)⟫
set_predicate RelGoodResponse / relGoodResponse_m (R S B L H r) in M using J :=
  ⟪∃ x ∈ R, ∃ y ∈ R, y ∈ B ∧ re_sat_l(L,r,x) ∧ re_sat_l(H,r,y) ∧ RelLe(S,x,y)⟫

/-- With a fixed actual clock, every positive (not necessarily invariant)
set admits a real-coded response strategy whose output projects onto a
cofinal subset of it. No perfect-tree construction needed. -/
theorem positive_response_game {w R S B T E L H : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J)
    (space : Fseq_space_d J w w T) (num : Gs_number_d J w T E)
    (clock : Turns Z w L H)
    (uniform : ∀ y A (seed : Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,
        v.val=w ∧ l.val=L ∧ h.val=H ∧ Turns W v l h)
    (positive : RelPositive R S B) :
    ∃ c σ,M.mem c R ∧ Gs_decode_d J w T E c σ ∧
      ∀ r,M.mem r R → Gm_follows_d J false w σ r → RelGoodResponse Z R S B L H r := by
  obtainₛ A,law := ⟪r ∈ R | ¬ RelGoodResponse(R,S,B,L,H,r)⟫
  rcases (ad_iff_l J Z.1 real space).mp ad A (fun r ar => ((law r).mp ar).1) with
    ⟨σ,sf,win⟩|⟨σ,sf,win⟩
  · obtain ⟨c,cr,dec⟩ := gs_encode_l J Z real num.function sf
    obtain ⟨y,yr,yB,cy⟩ := positive c cr
    obtain ⟨r,rr,ry,follow,odd⟩ := relative_play_split Z real space num cr yr dec cy clock uniform true
    obtain ⟨x,xf,even⟩ := re_exists_l J Z clock.left.1 ((real.2 r).mp rr)
    have xr := (real.2 x).mpr xf
    have xr' : RelLe S x r := clock_reindex_relative Z ((real.2 r).mp rr) clock uniform false even
    exact (((law r).mp (win r rr follow)).2
      ⟨x,xr,y,yr,yB,even,odd,rel_le_trans Z xr' ry⟩).elim
  · obtain ⟨c,cr,dec⟩ := gs_encode_l J Z real num.function sf
    exact ⟨c,σ,cr,dec,fun r rr follow => Classical.byContradiction fun no =>
      win r rr follow ((law r).mpr ⟨rr,no⟩)⟩

theorem response_cofinal {w R S B T E L H c σ : M.Domain}
    (real : Baire_d J w R) (space : Fseq_space_d J w w T)
    (num : Gs_number_d J w T E) (clock : Turns Z w L H)
    (uniform : ∀ y A (seed : Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,
        v.val=w ∧ l.val=L ∧ h.val=H ∧ Turns W v l h)
    (cr : M.mem c R) (dec : Gs_decode_d J w T E c σ)
    (win : ∀ r,M.mem r R → Gm_follows_d J false w σ r → RelGoodResponse Z R S B L H r) :
    ∀ z,M.mem z R → ∃ r y,M.mem r R ∧ M.mem y R ∧
      Gm_follows_d J false w σ r ∧ Re_d J H r y ∧ M.mem y B ∧ RelLe S z y := by
  intro z zr
  obtain ⟨p,pr,cp,zp⟩ := rel_le_canonical_pair Z (S:=S) real cr zr
  obtain ⟨r,rr,_,follow,even⟩ := relative_play_split Z real space num cr pr dec cp clock uniform false
  obtain ⟨x,xr,y,yr,yB,even',odd,xy⟩ := win r rr follow
  obtain rfl := re_unique_l J Z.1 even' even
  exact ⟨r,y,rr,yr,follow,odd,yB,rel_le_trans Z zp xy⟩

#print axioms positive_response_game
#print axioms response_cofinal
end UltimateL.HODSeat.RelativeDegree
