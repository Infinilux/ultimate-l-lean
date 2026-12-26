import ColumnProductFactors
import UBOrdinalRecordDecode
import YesMetaZFC.SetTheory.Ord.Code.SquareCertificate
import YesMetaZFC.SetTheory.Card.CountablePair
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
variable {M V W : Structure.{0}} (Z : M.Models ZF) (S : V.Models ZF) (T : W.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l (ZF.modelsKP S)
local_alias "L" => kp_pair_l (ZF.modelsKP T)

include S Z in
theorem ordinal_pair_code_image (e : FullMap V M) {E C : V.Domain}
    (total : ∀ t,V.mem t E → ∃ c,PairRecord S t c)
    (law : PairRelCode S E C) : PairRelCode Z (e.map E) (e.map C) := by
  intro c
  constructor
  · intro cc
    obtain ⟨b,bc,rfl⟩ := (e.full C c).mp cc
    obtain ⟨t,tE,tb⟩ := (law b).mp bc
    exact ⟨e.map t,e.mem.mpr tE,pair_record_image Z S e tb⟩
  · rintro ⟨t,tE,tc⟩
    obtain ⟨t',t'E,rfl⟩ := (e.full E t).mp tE
    obtain ⟨c',r'⟩ := total t' t'E
    have same := pair_record_unique Z (pair_record_image Z S e r') tc
    exact same ▸ e.mem.mpr ((law c').mpr ⟨t',t'E,r'⟩)

include Z in
theorem countable_pair_square {w μ : M.Domain} (hw : M.IsOmega w) (oμ : M.IsOrdinal μ)
    (ct : M.CardinalLessOrEqual J μ w) :
    ∃ η, M.IsOrdinal η ∧ M.CardinalLessOrEqual J η w ∧
      ∀ a b c,M.mem a μ → M.mem b μ → Oc_pair_d J a b c → M.mem c η := by
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct Z J μ μ
  obtain ⟨η,F,cert⟩ := oc_square_exists_l Z oμ prod
  obtain ⟨R,ord,collapse,range⟩ := cert.collapse_l Z
  have well := ord.isSetCodedWellOrder Z oμ
  have eq : M.Equinumerous J X η := Structure.IsWellOrderType.equinumerous Z J well ⟨F,collapse,range⟩
  obtain ⟨k,kj⟩ := eq.symm Z J
  obtain ⟨g,gj⟩ := ZF.countable_product_l J Z hw ct ct prod
  obtain ⟨v,vj⟩ := ZF.exists_compositionInjection Z J kj.1 gj
  refine ⟨η,cert.2.2.1,⟨v,vj⟩,?_⟩
  intro a b c am bm code
  obtain ⟨p,pp⟩ := J.total a b
  have px := (prod p).mpr ⟨a,am,b,bm,pp⟩
  obtain ⟨d,dd,pd⟩ := cert.2.2.2.1.2.1 p px
  have alt := (cert.codes_l Z a b d).mpr ⟨p,px,pp,pd⟩
  exact (oc_pair_unique_l J Z alt.1 code) ▸ alt.2


include Z S T in
theorem countable_ordinal_relation_reflect (e : FullMap V M) (h : FullMap W M)
    {w : M.Domain} {μ E : V.Domain} {ν : W.Domain}
    (hw : M.IsOmega w) (oμ : V.IsOrdinal μ) (oν : W.IsOrdinal ν)
    (same : e.map μ=h.map ν) (ct : M.CardinalLessOrEqual J (e.map μ) w)
    (sub : ∀ t,V.mem t E → ∃ a b,V.mem a μ ∧ V.mem b μ ∧ KPair_d V t a b)
    (transfer : ∀ c : V.Domain,∀ η : M.Domain,M.IsOrdinal η → M.CardinalLessOrEqual J η w →
      M.MemberSubset (e.map c) η → ∃ d : W.Domain,h.map d=e.map c) :
    ∃ A : W.Domain,h.map A=e.map E := by
  have total t (tE : V.mem t E) : ∃ c,PairRecord S t c := by
    obtain ⟨a,b,am,bm,ab⟩ := sub t tE
    obtain ⟨c,_,r⟩ := pair_record_exists S (oμ.mem am) (oμ.mem bm) ab
    exact ⟨c,r⟩
  obtain ⟨C,_,law⟩ := pair_rel_code_exists S total
  have read := ordinal_pair_code_image Z S e total law
  have o := (KP.kp_ord_image_l (ZF.modelsKP S) K e.map e.inj e.full).mp oμ
  obtain ⟨η,oη,ctη,bound⟩ := countable_pair_square Z hw o ct
  have sub' t (tt : M.mem t (e.map E)) : ∃ a b,M.mem a (e.map μ) ∧ M.mem b (e.map μ) ∧ KPair_d M t a b := by
    obtain ⟨p,pE,rfl⟩ := (e.full E t).mp tt
    obtain ⟨a,b,am,bm,ab⟩ := sub p pE
    exact ⟨e.map a,e.map b,e.mem.mpr am,e.mem.mpr bm,image_kpair_l e.map e.full ab⟩
  have csub : M.MemberSubset (e.map C) η := by
    intro c cc
    obtain ⟨t,tE,a,b,p,ab⟩ := (read c).mp cc
    obtain ⟨u,v,um,vm,uv⟩ := sub' t tE
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p uv
    exact bound a b c um vm ab
  obtain ⟨D,eq⟩ := transfer C η oη ctη csub
  obtain ⟨A,ea,_⟩ := pair_rel_decode Z T h oν (fun t ht=>same ▸ sub' t ht) (eq.symm ▸ read)
  exact ⟨A,ea⟩
#print axioms countable_ordinal_relation_reflect
#print axioms ordinal_pair_code_image
#print axioms countable_pair_square
end UltimateL.RouteCol

