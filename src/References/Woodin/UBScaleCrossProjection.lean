import UBScaleMeasureCore

/-! Projection comparison: match actual representatives modulo the
source measure, use pullback of a large set along the source projection,
then commute an actual projection square on a measure-one carrier.
The two rank labels, not merely projection-existence, agree. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

private set_predicate MatchP / matchP_m (θ U j f g) in M :=
  ⟪∃ A ∈ U, ∀ i ∈ A, ∃ l a, rd_entry0_sat_l(i,l,j) ∧ a ∈ θ ∧
    rd_entry0_sat_l(i,a,f) ∧ rd_entry0_sat_l(l,a,g)⟫

include Z in
theorem native_match_table (θ U j G H : M.Domain) :
    ∃ C, ∀ f g, Rd_entry_d f g C ↔
       M.mem f G ∧ M.mem g H ∧ ModMatch θ U j f g := by
  obtain ⟨X,xp⟩ := ZF.exists_cartesianProduct Z I G H
  obtainₛ C,read := ⟪p ∈ X | ∃ f g, kpair0_sat_l(p,f,g) ∧ MatchP(θ,U,j,f,g)⟫ using I
  refine ⟨C,?_⟩
  intro f g
  constructor
  · rintro ⟨p,code,pc⟩
    obtain ⟨px,f',g',pcode,mat⟩ := (read p).mp pc
    obtain ⟨f'',fg,g'',gh,pcode'⟩ := (xp p).mp px
    obtain ⟨rfl,rfl⟩ := I.injective code pcode
    obtain ⟨rfl,rfl⟩ := I.injective code pcode'
    exact ⟨fg,gh,mat⟩
  · rintro ⟨fg,gh,mat⟩
    obtain ⟨p,code⟩ := I.total f g
    exact ⟨p,code,(read p).mpr ⟨(xp p).mpr ⟨f,fg,g,gh,code⟩,f,g,code,mat⟩⟩

include Z in
/-- The required set of representative pairs is generated internally by
Separation rather than handed in as another external correspondence. -/
theorem core_matches_rank_identity
    {D E θ U V j G H α β q r : M.Domain}
    (qdef : RestrictedRankChart Z D θ U G α q)
    (rdef : RestrictedRankChart Z E θ V H β r)
    (u : FilterZF.IsFilter_d D U) (jf : M.IsSetFunction I j) (core : CorePullback U V j)
    (left : ∀ f, M.mem f G → ∃ g, M.mem g H ∧ ModMatch θ U j f g)
    (right : ∀ g, M.mem g H → ∃ f, M.mem f G ∧ ModMatch θ U j f g) :
    α=β ∧ ∀ f g a b, ModMatch θ U j f g → Rd_entry_d f a q → Rd_entry_d g b r → a=b := by
  obtain ⟨C,c⟩ := native_match_table Z θ U j G H
  have coverL f (fg : M.mem f G) : ∃ g, M.mem g H ∧ Rd_entry_d f g C := by
    obtain ⟨g,gh,mat⟩ := left f fg
    exact ⟨g,gh,(c f g).mpr ⟨fg,gh,mat⟩⟩
  have coverR g (gh : M.mem g H) : ∃ f, M.mem f G ∧ Rd_entry_d f g C := by
    obtain ⟨f,fg,mat⟩ := right g gh
    exact ⟨f,fg,(c f g).mpr ⟨fg,gh,mat⟩⟩
  obtain ⟨eq,same⟩ := core_pair_correspondence Z qdef rdef u jf core
    (fun f g _ _ fg => ((c f g).mp fg).2.2) coverL coverR
  exact ⟨eq,fun f g a b mat fa gb => same f g a b ((c f g).mpr
    ⟨qdef.rank.input_mem_of_pairMember fa,rdef.rank.input_mem_of_pairMember gb,mat⟩) fa gb⟩

def ProjectionSquare (U₁ j₀ j₁ t₀ t₁ : M.Domain) : Prop :=
  ∃ A, M.mem A U₁ ∧ ∀ x, M.mem x A →
    ∃ y x' y', Rd_entry_d x y t₀ ∧ Rd_entry_d x x' j₁ ∧
       Rd_entry_d y y' j₀ ∧ Rd_entry_d x' y' t₁

include Z in
theorem composition_mod_match
    {D₀ D₁ E₀ E₁ θ U₀ U₁ j₀ j₁ t₀ t₁ q₀ q₁ r₀ r₁ : M.Domain}
    (u₁ : FilterZF.IsFilter_d D₁ U₁)
    (jf : M.IsSetFunction I j₀)
    (tf : Fn0_d D₁ D₀ t₀) (tf' : Fn0_d E₁ E₀ t₁)
    (push : Ed_push_d D₁ D₀ U₁ t₀ U₀)
    (square : ProjectionSquare U₁ j₀ j₁ t₀ t₁)
    (qf : Fn0_d D₀ θ q₀) (rf : Fn0_d E₀ θ r₀)
    (mat : ModMatch θ U₀ j₀ q₀ r₀)
    (cq : Cp0_d D₁ D₀ θ t₀ q₀ q₁)
    (cr : Cp0_d E₁ E₀ θ t₁ r₀ r₁) : ModMatch θ U₁ j₁ q₁ r₁ := by
  obtain ⟨A,au,read⟩ := mat
  obtain ⟨_,B,bu,bpre⟩ := (push A).mp au
  obtain ⟨C,cu,comm⟩ := square
  obtain ⟨S,su,sb,sc⟩ := u₁.2.2.2 B C bu cu
  refine ⟨S,su,?_⟩
  intro x xs
  obtain ⟨xd,y,ya,xy⟩ := (bpre x).mp (sb x xs)
  obtain ⟨y',x',v,xy',xx',yv,xv⟩ := comm x (sc x xs)
  obtain rfl := (fn0_function_l K tf).1.2 x y y' xy xy'
  obtain ⟨v',a,yv',aθ,ya₀,va₀⟩ := read y ya
  obtain rfl := jf.2 y v v' yv yv'
  have x'E := (fn0_function_l K tf').input_mem_of_pairMember xv
  obtain ⟨k,kd,b,bθ,xk,kb,xb⟩ := cq.2 x xd
  obtain ⟨l,le,c,cθ,xl,lc,xc⟩ := cr.2 x' x'E
  obtain rfl := (fn0_function_l K tf).1.2 x y k xy xk
  obtain rfl := (fn0_function_l K tf').1.2 x' v l xv xl
  obtain rfl := (fn0_function_l K qf).1.2 y a b ya₀ kb
  obtain rfl := (fn0_function_l K rf).1.2 v a c va₀ lc
  exact ⟨x',a,xx',aθ,xb,xc⟩

include Z in
/-- Once the rank-identity hypotheses from the two rows have been
verified, the comparison along their actual Rudin--Keisler projection
commutes for arbitrary representatives of the projections. -/
theorem actual_cross_projection_labels
    {D₀ D₁ E₀ E₁ θ U₀ U₁ V₁ j₀ j₁ t₀ t₁ q₀ q₁ r₀ r₁ : M.Domain}
    {G H α β q r a b : M.Domain}
    (u₁ : FilterZF.IsFilter_d D₁ U₁)
    (jf₀ : M.IsSetFunction I j₀) (jf₁ : M.IsSetFunction I j₁)
    (tf : Fn0_d D₁ D₀ t₀) (tf' : Fn0_d E₁ E₀ t₁)
    (push : Ed_push_d D₁ D₀ U₁ t₀ U₀)
    (square : ProjectionSquare U₁ j₀ j₁ t₀ t₁)
    (qf : Fn0_d D₀ θ q₀) (rf : Fn0_d E₀ θ r₀)
    (mat : ModMatch θ U₀ j₀ q₀ r₀)
    (cq : Cp0_d D₁ D₀ θ t₀ q₀ q₁)
    (cr : Cp0_d E₁ E₀ θ t₁ r₀ r₁)
    (qdef : RestrictedRankChart Z D₁ θ U₁ G α q)
    (rdef : RestrictedRankChart Z E₁ θ V₁ H β r)
    (core : CorePullback U₁ V₁ j₁)
    (left : ∀ f, M.mem f G → ∃ g, M.mem g H ∧ ModMatch θ U₁ j₁ f g)
    (right : ∀ g, M.mem g H → ∃ f, M.mem f G ∧ ModMatch θ U₁ j₁ f g)
    (qa : Rd_entry_d q₁ a q) (rb : Rd_entry_d r₁ b r) : a=b :=
  (core_matches_rank_identity Z qdef rdef u₁ jf₁ core left right).2 q₁ r₁ a b
    (composition_mod_match Z u₁ jf₀ tf tf' push square qf rf mat cq cr) qa rb

#print axioms native_match_table
#print axioms core_matches_rank_identity
#print axioms composition_mod_match
#print axioms actual_cross_projection_labels
end UltimateL.HODSeat.UBScaleSource
