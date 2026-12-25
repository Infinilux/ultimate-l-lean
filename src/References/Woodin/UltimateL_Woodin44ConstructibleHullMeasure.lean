import UltimateL_Woodin44ConstructibleResponses

/-! The existing AD/DC fine hull measure can be used in place of
Turing-degree cones. The generators of each hull yield the same
relative constructible model: both oracle evaluation and unpacking
are computed in every local model containing the inputs. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative
open Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Sealing UltimateL.Intro.Wadge
open UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "Kp" => ZF.models_kpi_l Z

include Z in
theorem gh_cj_np_image {L : Structure.{0}} (W : L.Models ZF) (e : FullMap L M)
    {N i j k : L.Domain} : Np_d (kp_pair_l (ZF.modelsKP W)) N i j k ↔
      Np_d J (e.map N) (e.map i) (e.map j) (e.map k) := by
  let read := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  constructor
  · rintro ⟨p,pij,pk⟩
    exact ⟨e.map p,image_kpair_l e.map e.full pij,(read p k N).mp pk⟩
  · rintro ⟨p,pij,pk⟩
    obtain ⟨q,qij⟩ := (kp_pair_l (ZF.modelsKP W)).total i j
    have eq := kpair_unique_l M Z.1 (image_kpair_l e.map e.full qij) pij
    exact ⟨q,qij,(read q k N).mpr (eq.symm ▸ pk)⟩

include Z in
/-- Unpacking a sequence coded by one Baire real is absolute to the
inner model containing the same numerical pairing graph. -/
theorem gh_cj_unpack_image {L : Structure.{0}} (W : L.Models ZF) (e : FullMap L M)
    {w N x i : L.Domain} {y : M.Domain}
    (f : Fn0_d (e.map w) (e.map w) y)
    (unpack : GhUnpack Z (e.map w) (e.map N) (e.map x) (e.map i) y) :
    ∃ y' : L.Domain, e.map y'=y := by
  let I := kp_pair_l (ZF.modelsKP W)
  let entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have condition (j a : L.Domain) (jw : L.mem j w) (aw : L.mem a w) :
      (∃ k, L.mem k w ∧ Np_d I N i j k ∧ Rd_entry_d k a x) ↔
        Rd_entry_d (e.map j) (e.map a) y := by
    rw [unpack _ (e.mem.mpr jw) _ (e.mem.mpr aw)]
    constructor
    · rintro ⟨k,kw,np,ka⟩
      exact ⟨e.map k,e.mem.mpr kw,(gh_cj_np_image Z W e).mp np,(entry k a x).mp ka⟩
    · rintro ⟨k,kw,np,ka⟩
      obtain ⟨k',kw',rfl⟩ := (e.full w k).mp kw
      exact ⟨k',kw',(gh_cj_np_image Z W e).mpr np,(entry k' a x).mpr ka⟩
  obtainₛ (point) y',yf,read := ⟪j ∈ w ↦ a ∈ w | a ∈ w ∧
    ∃ k ∈ w, Np_d(N,i,j,k) ∧ rd_entry0_sat_l(k,a,x)⟫ using I
  case total =>
    intro j jw
    obtain ⟨a,aw,ja⟩ := f.2.1 (e.map j) (e.mem.mpr jw)
    obtain ⟨b,bw,rfl⟩ := (e.full w a).mp aw
    exact ⟨b,bw,(condition j b jw bw).mpr ja⟩
  case unique =>
    intro j jw a b ha hb
    exact e.inj ((fn0_function_l K f).1.2 _ _ _
      ((condition j a jw ha.1).mp ha.2) ((condition j b jw hb.1).mp hb.2))
  have up := KP.kp_function_from_to_image_l (ZF.modelsKP W) K e.map e.inj e.full yf
  refine ⟨y',?_⟩
  apply Fn0_d.ext_l Z.1 (fn0_of_function_l K up) f
  intro j jw
  obtain ⟨j',jw',rfl⟩ := (e.full w j).mp jw
  obtain ⟨b,bw,jb⟩ := yf.2.2 j' jw'
  exact ⟨e.map b,(entry j' b y').mp jb,
    (condition j' b jw' bw).mp (((read j' b).mp jb).2.2)⟩

include Z in
/-- Every single-generator hull from the new evaluator is contained
in the literal L[p,d]. No choice principle in this local model is
needed for this containment. -/
theorem gh_cj_hull_inside_relative {w R T U V E o N P p d H S : M.Domain}
    (real : Baire_d J w R) (sd : Seed (M:=M) p d S)
    (ground : L_d T ∧ L_d U ∧ L_d V ∧ L_d E ∧ L_d N)
    (rel : ∀ c x y, M.mem c R → M.mem x R → M.mem y R →
      (GhRun P c x y ↔ GhCjEval w T U V E o c x y))
    (gen : GhGenerates Z w R N P o d H) :
    ∀ y, M.mem y H → La_d S y := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z sd.transitive
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z sd.transitive).inj,(la_inner_l Z sd.transitive).full⟩
  let w' : L.Domain := ⟨w,la_ordinal_l S Kp sd.transitive (real.1.isOrdinal K)⟩
  let T' : L.Domain := ⟨T,la_of_l_l Z sd.transitive ground.1⟩
  let U' : L.Domain := ⟨U,la_of_l_l Z sd.transitive ground.2.1⟩
  let V' : L.Domain := ⟨V,la_of_l_l Z sd.transitive ground.2.2.1⟩
  let E' : L.Domain := ⟨E,la_of_l_l Z sd.transitive ground.2.2.2.1⟩
  let N' : L.Domain := ⟨N,la_of_l_l Z sd.transitive ground.2.2.2.2⟩
  obtainₛ X,xr := ⟪z ∈ R | la_sat_l(S,z)⟫ using J
  have closed : GhClosedReals Z w R N P o X := by
    refine ⟨fun x hx => ((xr x).mp hx).1,?_⟩
    intro i iw c cx x xx y yr h
    obtain ⟨cr,cl⟩ := (xr c).mp cx
    obtain ⟨xR,xl⟩ := (xr x).mp xx
    let c' : L.Domain := ⟨c,cl⟩
    let x' : L.Domain := ⟨x,xl⟩
    have yf := fn0_of_function_l K ((real.2 y).mp yr)
    apply (xr y).mpr
    refine ⟨yr,?_⟩
    rcases h with ⟨eq,run,_⟩|⟨j,jw,ij,un⟩
    · have ol := la_transitive_l S Kp sd.transitive w'.property (eq ▸ iw)
      let o' : L.Domain := ⟨o,ol⟩
      have raw : GhCjEval (e.map w') (e.map T') (e.map U') (e.map V') (e.map E') (e.map o')
        (e.map c') (e.map x') y := (rel c x y cr xR yr).mp run
      obtain ⟨v,eq⟩ := gh_cj_eval_image Z W e yf raw
      exact eq ▸ v.property
    · let j' : L.Domain := ⟨j,la_transitive_l S Kp sd.transitive w'.property jw⟩
      have raw : GhUnpack Z (e.map w') (e.map N') (e.map x') (e.map j') y := un
      obtain ⟨v,eq⟩ := gh_cj_unpack_image Z W e yf raw
      exact eq ▸ v.property
  have dX := (xr d).mpr ⟨gen.2.1.1 d gen.1,sd.contains_right Z⟩
  exact fun y yh => ((xr y).mp (gen.2.2 X dX closed y yh)).2

/-- An actual native fine countably complete ultrafilter, carrying the
source-compatible local models. This is the AD/DC_R cone argument
with a finite-program hull presentation of the degrees. -/
theorem gh_cj_constructible_hull_measure {w R : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) :
    ∃ N P o D U, M.IsPowerSetOf D R ∧ M.mem o w ∧ (∀ z, ¬ M.mem z o) ∧
      GhMartin Z w R N P o D U ∧ Maximal_d (ℳ:=M) D U ∧ FilterZF.Cc_d (M:=M) w D U ∧
      (∀ c, M.mem c R → ∃ A, M.mem A U ∧ ∀ H, M.mem H A → M.mem c H) ∧
      (∃ B, M.mem B U ∧ ∀ H, M.mem H B → ∃ d, GhGenerates Z w R N P o d H) ∧
      ∀ p d H S, Seed (M:=M) p d S → GhGenerates Z w R N P o d H →
        ∀ y, M.mem y H → La_d S y := by
  obtain ⟨o,oz,ow⟩ := real.1.1.1
  obtain ⟨T,U,V,E,N,basis,np,t,u,v,e,n⟩ := gh_cj_constructible_numbering Z real
  obtain ⟨P,resp,rel⟩ := gh_cj_response_relation Z real basis oz ow
  obtainₛ D,pow := ⟪𝒫(R)⟫
  obtain ⟨μ,law⟩ := gh_martin_exists Z w R N P o D
  have max := gh_martin_maximal Z real np oz ow resp pow law ad
  have cc := gh_martin_complete Z real np pow law dc
  have fine c cr := gh_martin_fine Z (c:=c) pow law cr
  obtainₛ B,b := ⟪H ∈ D | ∃ d, GhGenerates(w,R,N,P,o,d,H)⟫
  have hit : M.mem B μ := by
    obtainₛ d,df,_read := ⟪w ↦ o⟫ using J via ow
    have dr := (real.2 d).mpr df
    exact (law B).mpr ⟨fun H bh => ((b H).mp bh).1,d,dr,
      fun x H gen _ => (b H).mpr ⟨(pow H).mpr gen.2.1.1,x,gen⟩⟩
  exact ⟨N,P,o,D,μ,pow,ow,oz,law,max,cc,fine,⟨B,hit,fun H h => ((b H).mp h).2⟩,
    fun p d H S sd gen => gh_cj_hull_inside_relative Z real sd ⟨t,u,v,e,n⟩ rel gen⟩

#print axioms gh_cj_np_image
#print axioms gh_cj_unpack_image
#print axioms gh_cj_hull_inside_relative
#print axioms gh_cj_constructible_hull_measure
end UltimateL.Intro.RankMarker
