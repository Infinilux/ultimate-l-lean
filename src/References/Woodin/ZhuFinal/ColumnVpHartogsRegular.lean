import ColumnVpHODTheta
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include C in
theorem vp_constant_real_injection {w R : M.Domain} (real : Baire_d I w R) :
    M.CardinalLessOrEqual I w R := by
  obtainₛ (point) F,ff,fr := ⟪n∈w ↦ y∈R | y∈R ∧ ∀i∈w,rd_entry0_sat_l(i,n,y)⟫ using I
  case total =>
    intro n nw
    obtain ⟨y,yf,yr⟩ := ZF.exists_constantFunction Z I (source:=w) nw
    have yR := (real.2 y).mpr yf
    exact ⟨y,yR,fun i iw=>(yr i n).mpr ⟨iw,rfl⟩⟩
  case unique =>
    rintro n nw y y' ⟨yr,one⟩ ⟨y'r,two⟩
    apply (fn0_of_function_l K ((real.2 y).mp yr)).ext_l Z.1 (fn0_of_function_l K ((real.2 y').mp y'r))
    intro i iw
    exact ⟨n,one i iw,two i iw⟩
  refine ⟨F,ff,?_⟩
  intro n m y ny my
  obtain ⟨_,yr,a⟩ := (fr n y).mp ny
  obtain ⟨_,_,b⟩ := (fr m y).mp my
  obtain ⟨o,_,ow⟩ := real.1.1.1
  exact ((real.2 y).mp yr).1.2 o n m (a o ow) (b o ow)

include C in
theorem vp_hartogs_real_regular {w R θ : M.Domain} (real : Baire_d I w R)
    (th : M.IsHartogsNumber I θ R) : M.IsRegularCardinal I θ := by
  obtain ⟨κ,card,b,bj⟩ := ZFC.cardinal_rep_l I C R
  obtain ⟨i,ii⟩ := vp_constant_real_injection C real
  obtain ⟨b',bj'⟩ := ZF.exists_inverseBijection Z I bj
  have inf : M.IsInfiniteCardinal I w κ := ⟨card,ZF.exists_compositionInjection Z I ii bj'.1⟩
  have hk : M.IsHartogsNumber I θ κ := by
    refine ⟨th.1,fun α oa=>?_⟩
    exact (th.2 α oa).trans ⟨fun ⟨f,fi⟩=>ZF.exists_compositionInjection Z I fi bj'.1,
      fun ⟨f,fi⟩=>ZF.exists_compositionInjection Z I fi bj.1⟩
  exact ZFC.hartogs_regular_l I C real.1 inf hk

include C in
theorem vp_hartogs_real_theta {R θ : M.Domain} (th : M.IsHartogsNumber I θ R) : Theta I R θ := by
  have neθ : ∃a,M.mem a θ := by
    apply Classical.byContradiction
    intro no
    exact th.not_cardinalLessOrEqual K (ZF.exists_inclusionInjection Z I (fun a aθ=>(no ⟨a,aθ⟩).elim))
  refine ⟨th.1,⟨neθ,?_⟩,?_⟩
  · rintro ⟨f,ff,fo⟩
    exact th.not_cardinalLessOrEqual K (ZFC.surjection_bound_l I C ff fo)
  · intro α aθ
    rintro ⟨⟨a,aa⟩,no⟩
    obtain ⟨i,ii⟩ := (th.2 α (th.1.mem aθ)).mp aθ
    obtainₛ (point) f,ff,fr := ⟪x∈R ↦ y∈α |
      rd_entry0_sat_l(y,x,i)∨((∀z∈α,¬rd_entry0_sat_l(z,x,i))∧y=a)⟫ using I
    case value =>
      intro x xr
      by_cases hit : ∃z,M.mem z α∧Rd_entry_d z x i
      · obtain ⟨z,za,zx⟩ := hit
        refine ⟨z,za,.inl zx,?_⟩
        rintro y (yx|⟨all,_⟩)
        · exact ii.2 z y x zx yx
        · exact (all z za zx).elim
      · have none : ∀z,M.mem z α→¬Rd_entry_d z x i := fun z za zx=>hit ⟨z,za,zx⟩
        refine ⟨a,aa,.inr ⟨none,rfl⟩,?_⟩
        rintro y (yx|⟨_,eq⟩)
        · exact (none y (ii.1.input_mem_of_pairMember yx) yx).elim
        · exact eq.symm
    apply no
    refine ⟨f,ff,?_⟩
    intro y ya
    obtain ⟨x,xr,yx⟩ := ii.1.2.2 y ya
    exact ⟨x,xr,(fr x y).mpr ⟨xr,.inl yx⟩⟩

#print axioms vp_hartogs_real_regular
#print axioms vp_hartogs_real_theta
end UltimateL.RouteCol


