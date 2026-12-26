import UBRelativeDegreePack
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

/-- Code a relative degree by its lower real cone, not by a choice of
representative. Equality of these sets is exactly mutual constructibility. -/
set_predicate RelDegree / relDegree_m (R S x d) in M :=
  ⟪∀ y, y ∈ d ↔ y ∈ R ∧ RelLe(S,y,x)⟫
set_predicate RelDegreeSpace / relDegreeSpace_m (R S D) in M :=
  ⟪∀ d, d ∈ D ↔ ∃ x ∈ R, RelDegree(R,S,x,d)⟫
set_predicate RelCone / relCone_m (R S c A) in M :=
  ⟪∀ x ∈ R, ∀ d, RelLe(S,c,x) → RelDegree(R,S,x,d) → d ∈ A⟫
set_predicate RelMartin / relMartin_m (R S D U) in M :=
  ⟪∀ A, A ∈ U ↔ A ⊆ D ∧ ∃ c ∈ R, RelCone(R,S,c,A)⟫

include Z in
theorem relative_degree (R S x : M.Domain) : ∃ d,RelDegree R S x d := by
  obtainₛ d,h := ⟪y ∈ R | RelLe(S,y,x)⟫
  exact ⟨d,h⟩
include Z in
theorem relative_degree_eq {R S x y d q : M.Domain} (xr : M.mem x R) (yr : M.mem y R)
    (a : RelDegree R S x d) (b : RelDegree R S y q) :
    d=q ↔ RelLe S x y ∧ RelLe S y x := by
  constructor
  · intro eq
    exact ⟨((b x).mp (eq ▸ (a x).mpr ⟨xr,rel_le_refl Z S x⟩)).2,
      ((a y).mp (eq.symm ▸ (b y).mpr ⟨yr,rel_le_refl Z S y⟩)).2⟩
  · rintro ⟨xy,yx⟩
    exact Z.1.eq_of_same_members _ _ fun z => (a z).trans
      ((and_congr_right fun _ => ⟨fun zx => rel_le_trans Z zx xy,fun zy => rel_le_trans Z zy yx⟩).trans (b z).symm)

include Z in
theorem relative_degree_space (R S : M.Domain) : ∃ D,RelDegreeSpace R S D := by
  obtainₛ D,h := ⟪d ∈ 𝒫(R) | ∃ x ∈ R, RelDegree(R,S,x,d)⟫
  exact ⟨D,fun d => (h d).trans ⟨And.right,fun ⟨x,xr,degree⟩ =>
    ⟨fun y yd => ((degree y).mp yd).1,x,xr,degree⟩⟩⟩
include Z in
theorem relative_martin_exists (R S D : M.Domain) : ∃ U,RelMartin R S D U := by
  obtainₛ U,h := ⟪A ∈ 𝒫(D) | ∃ c ∈ R, RelCone(R,S,c,A)⟫
  exact ⟨U,h⟩

/-- The cone measure is a true internal maximal proper filter on the
actual quotient of constructibility degrees. -/
theorem relative_martin_maximal {w R S D U : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J)
    (space : RelDegreeSpace R S D) (law : RelMartin R S D U) :
    Maximal_d (ℳ:=M) D U := by
  have filt : IsFilter_d (ℳ:=M) D U := by
    refine ⟨fun A h => ((law A).mp h).1,?_,?_,?_⟩
    · obtain ⟨z,_,zw⟩ := real.1.1.1
      obtain ⟨c,cf,_⟩ := fn0_constant_l K (A:=w) zw
      have cr := (real.2 c).mpr (fn0_function_l K cf)
      exact (law D).mpr ⟨fun _ h => h,c,cr,fun x xr d _ degree => (space d).mpr ⟨x,xr,degree⟩⟩
    · intro A B au ab bd
      obtain ⟨_,c,cr,cone⟩ := (law A).mp au
      exact (law B).mpr ⟨bd,c,cr,fun x xr d cx degree => ab d (cone x xr d cx degree)⟩
    · intro A B au bu
      obtain ⟨sub,c,cr,ca⟩ := (law A).mp au
      obtain ⟨_,b,br,cb⟩ := (law B).mp bu
      obtain ⟨p,pr,cp,bp⟩ := rel_le_canonical_pair Z (S:=S) real cr br
      obtainₛ C,h := ⟪d ∈ A | d ∈ B⟫
      refine ⟨C,(law C).mpr ⟨fun d cd => sub d ((h d).mp cd).1,p,pr,?_⟩,
        fun d hd => ((h d).mp hd).1,fun d hd => ((h d).mp hd).2⟩
      intro x xr d px degree
      exact (h d).mpr ⟨ca x xr d (rel_le_trans Z cp px) degree,
        cb x xr d (rel_le_trans Z bp px) degree⟩
  have proper : Proper_d (ℳ:=M) U := by
    intro A au
    obtain ⟨_,c,cr,cone⟩ := (law A).mp au
    obtain ⟨d,degree⟩ := relative_degree Z R S c
    exact ⟨d,cone c cr d (rel_le_refl Z S c) degree⟩
  apply maximal_of_decides_d K filt proper
  intro A B sub diff
  obtainₛ C,h := ⟪x ∈ R | ∃ d ∈ A, RelDegree(R,S,x,d)⟫
  have cs : M.MemberSubset C R := fun x xc => ((h x).mp xc).1
  have inv x y (xr : M.mem x R) (yr : M.mem y R) (xy : RelLe S x y) (yx : RelLe S y x) :
      M.mem x C ↔ M.mem y C := by
    have one {x y : M.Domain} (xr : M.mem x R) (yr : M.mem y R) (xy : RelLe S x y)
        (yx : RelLe S y x) (xc : M.mem x C) : M.mem y C := by
      obtain ⟨_,d,da,dx⟩ := (h x).mp xc
      obtain ⟨q,dy⟩ := relative_degree Z R S y
      obtain rfl := (relative_degree_eq Z xr yr dx dy).mpr ⟨xy,yx⟩
      exact (h y).mpr ⟨yr,d,da,dy⟩
    exact ⟨one xr yr xy yx,one yr xr yx xy⟩
  obtain ⟨c,cr,dec⟩ := relative_cone_dichotomy Z real ad cs inv
  rcases dec with yes|no
  · refine .inl ((law A).mpr ⟨sub,c,cr,?_⟩)
    intro x xr d cx deg
    obtain ⟨_,q,qa,qx⟩ := (h x).mp (yes x xr cx)
    exact ((relative_degree_eq Z xr xr qx deg).mpr
      ⟨rel_le_refl Z S x,rel_le_refl Z S x⟩) ▸ qa
  · refine .inr ((law B).mpr ⟨fun d db => ((diff d).mp db).1,c,cr,?_⟩)
    intro x xr d cx deg
    exact (diff d).mpr ⟨(space d).mpr ⟨x,xr,deg⟩,
      fun da => no x xr cx ((h x).mpr ⟨xr,d,da,deg⟩)⟩

/-- Countable completeness does not use a selector for all degree
representatives: choose only a sequence of cone bases via actual DC. -/
theorem relative_martin_complete {w R S D U : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w)
    (space : RelDegreeSpace R S D) (law : RelMartin R S D U) :
    FilterZF.Cc_d (M:=M) w D U := by
  intro F ff
  obtainₛ W,un := ⟪w ∪ R⟫
  obtainₛ T,_rel,read := ⟪i,c ∈ W | ∃ A, rd_entry0_sat_l(i,A,F) ∧ RelCone(R,S,c,A)⟫ using J
  have total i (iw : M.mem i w) : ∃ c,M.mem c R ∧ Rd_entry_d i c T := by
    obtain ⟨A,au,ia⟩ := ff.2.1 i iw
    obtain ⟨_,c,cr,cone⟩ := (law A).mp au
    exact ⟨c,cr,(read i c).mpr ⟨(un i).mpr (.inl iw),(un c).mpr (.inr cr),A,ia,cone⟩⟩
  obtain ⟨f,fn,pick⟩ := dc_uniformize_l Z real.1 dc total
  obtain ⟨c,cr,upper⟩ := relative_pack_sequence Z (S:=S) real fn
  obtain ⟨d,degree⟩ := relative_degree Z R S c
  refine ⟨d,(space d).mpr ⟨c,cr,degree⟩,?_⟩
  intro i A iw ia
  obtain ⟨b,br,ib⟩ := fn.2.1 i iw
  obtain ⟨_,_,B,ii,cone⟩ := (read i b).mp (pick i b ib)
  obtain rfl := (fn0_function_l K ff).1.2 i A B ia ii
  exact cone c cr d (upper i b ib) degree

#print axioms relative_degree_eq
#print axioms relative_degree_space
#print axioms relative_martin_maximal
#print axioms relative_martin_complete
end UltimateL.HODSeat.RelativeDegree
