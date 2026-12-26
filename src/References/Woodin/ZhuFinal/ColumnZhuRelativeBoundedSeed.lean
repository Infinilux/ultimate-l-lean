import ColumnZhuBoundedSeedHull
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 5000000

include Z W in
/-- Actual regularity of the original ordinal descends to its full
all-ordinal inner model. This uses an actual old cofinal map, not
cardinal arithmetic in the larger model. -/
theorem zhu_regular_down (e:FullMap N M) {w κ:N.Domain}
    (hw:N.IsOmega w) (wk:N.mem w κ) (reg:M.IsRegularCardinal J (e.map κ)):
    N.IsRegularCardinal I κ:=by
  have card:N.IsCardinal I κ:=by
    refine ⟨(KP.kp_ord_image_l k K e.map e.inj e.full).mpr reg.isCardinal.1,fun a aκ eq=>?_⟩
    obtain ⟨g,gb⟩:=eq
    exact reg.isCardinal.2 _ (e.mem.mpr aκ) ⟨e.map g,
      image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full gb.1,
      Wadge.move_onto W Z e.inj e.full gb.2⟩
  have inf:N.IsInfiniteCardinal I w κ:=⟨card,ZF.exists_inclusionInjection W I (card.1.transitive.memberSubset wk)⟩
  have lim:=ZF.infiniteCardinal_isLimitOrdinal W I hw (ZF.omega_cardinal_l I W hw) inf
  refine ⟨card,lim.hasCofinalOrdinalSequence_self W I,?_⟩
  intro a ⟨F,fc⟩
  rcases KP.ordinal_trichotomy_l k card.1 fc.isIncreasing.1.1.1 with eq|lt|gt
  · exact .inl eq
  · exact .inr lt
  · obtain ⟨R,rr,ru⟩:=fc.isLimit.2.2
    have ff:=fc.isSetFunctionFromTo
    have fe:=KP.kp_function_from_to_image_l k K e.map e.inj e.full ff
    obtainₛ Y,yr:=⟪ranₛ(e.map F)⟫ using J
    obtain ⟨b,bκ,upper⟩:=(reg.range_bounded_of_domain_mem Z J (e.mem.mpr gt) fe yr).exists_bound
    obtain ⟨b0,bk0,rfl⟩:=(e.full κ b).mp bκ
    obtain ⟨q,qr,bq⟩:=(ru b0).mp bk0
    obtain ⟨i,iq⟩:=(rr q).mp qr
    have eq:Rd_entry_d (e.map i) (e.map q) (e.map F):=(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 _ _ _).mp iq
    have h:=upper (e.map q) ((yr _).mpr ⟨e.map i,eq⟩)
    exact (h.elim (fun same=>KP.mem_irrefl_d K _ (same.symm ▸ e.mem.mpr bq))
      (fun lt=>KP.mem_irrefl_d K _ ((reg.isCardinal.1.mem bκ).transitive _ lt _ (e.mem.mpr bq)))).elim

include Z in
/-- Bounded constructibility in the original non-choice universe.
The hull and condensation are performed in actual L(A,x), which is
ZFC for the ordinal predicate; both resulting ordinals and exact
truncated seed and Ready stage return through its full map. -/
theorem zhu_relative_bounded_seed {w κ A S x y:M.Domain}
    (hw:M.IsOmega w) (wk:M.mem w κ) (reg:M.IsRegularCardinal J κ)
    (sub:M.MemberSubset A κ) (xf:Fn0_d w w x) (yf:Fn0_d w w y)
    (seed:Seed (M:=M) A x S) (named:La_d S y):
    ∃α Q V β D,M.mem α κ∧(∀a,M.mem a Q↔M.mem a A∧M.mem a α)∧
      Seed (M:=M) Q x V∧M.mem β κ∧Ja_d V β D∧M.mem y D:=by
  let L:=relativeModel Z S
  let W:=la_model_zf_l S Z seed.transitive
  let k:=ZF.modelsKP W
  let im:=la_inner_l Z seed.transitive
  let e:FullMap L M:=⟨Subtype.val,im.inj,im.full⟩
  let w0:L.Domain:=⟨w,la_ordinal_l S (ZF.models_kpi_l Z) seed.transitive (hw.isOrdinal K)⟩
  let κ0:L.Domain:=⟨κ,la_ordinal_l S (ZF.models_kpi_l Z) seed.transitive reg.isCardinal.1⟩
  let A0:L.Domain:=⟨A,seed.contains_left Z⟩
  let x0:L.Domain:=⟨x,seed.contains_right Z⟩
  let y0:L.Domain:=⟨y,named⟩
  let S0:L.Domain:=⟨S,la_seed_l S (ZF.models_kpi_l Z)⟩
  have hw0:=la_omega_l S Z seed.transitive hw
  have wk0:L.mem w0 κ0:=wk
  have reg0:=zhu_regular_down Z W e hw0 wk0 reg
  have sub0:L.MemberSubset A0 κ0:=(image_subset_iff_l e.map e.inj e.full).mp sub
  have xf0:Fn0_d w0 w0 x0:=(rq_fn_image_l W Z e.map e.inj e.full w0 w0 x0).mpr xf
  have yf0:Fn0_d w0 w0 y0:=(rq_fn_image_l W Z e.map e.inj e.full w0 w0 y0).mpr yf
  obtain ⟨S1,seed1⟩:=seed_exists W A0 x0
  have eq:S1=S0:=Subtype.ext ((seed1.image Z W im).unique Z seed)
  have s0:Seed (M:=L) A0 x0 S0:=eq ▸ seed1
  let AC:=ordinal_real_relative_zfc Z hw (fun a aA=>reg.isCardinal.1.mem (sub a aA)) xf seed
  obtain ⟨α,Q,V,β,D,ak,read,sv,bk,lev,yd⟩:=zhu_bounded_seed_hull AC hw0 wk0 reg0 sub0 xf0 yf0 s0
    (la_model_all_l Z seed.transitive)
  have rd a:M.mem a (e.map Q)↔M.mem a A∧M.mem a (e.map α):=by
    constructor
    · intro aq
      obtain ⟨u,uq,rfl⟩:=(e.full Q a).mp aq
      obtain ⟨ua,uα⟩:=(read u).mp uq
      exact ⟨e.mem.mpr ua,e.mem.mpr uα⟩
    · rintro ⟨aa,aα⟩
      obtain ⟨u,ua,rfl⟩:=(e.full A0 a).mp aa
      exact e.mem.mpr ((read u).mpr ⟨ua,e.mem.mp aα⟩)
  have lj:Ja_d (e.map V) (e.map β) (e.map D):=
    ⟨(KP.kp_ord_image_l k K e.map e.inj e.full).mp lev.1,
      ja_value_image_l e.map e.inj e.full lev.2⟩
  exact ⟨e.map α,e.map Q,e.map V,e.map β,e.map D,e.mem.mpr ak,rd,sv.image Z W im,
    e.mem.mpr bk,lj,e.mem.mpr yd⟩
#print axioms zhu_regular_down
#print axioms zhu_relative_bounded_seed
end UltimateL.RouteCol
