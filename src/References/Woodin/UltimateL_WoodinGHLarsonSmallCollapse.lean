import UltimateL_RelativeTrace
import YesMetaZFC.Model.Forcing.Collapse.NameCode
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Cardinal
import YesMetaZFC.SetTheory.Continuum

/-! The second-stage small collapse: actual finite conditions, the true
generic recovered from its union, and preservation of the next cardinal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u
variable {N M : Structure.{u}}

theorem gh_larson_small_collapse_order (Z : N.Models ZF) {w κ : N.Domain}
    (hw : N.IsOmega w) (hk : N.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) w κ) :
    ∃ B R, Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w κ B ∧
      Cond_order_d N B R B ∧
      (∀ p q, Entry_d N p q R ↔ N.mem p B ∧ N.mem q B ∧ N.MemberSubset q p) ∧
      N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) B κ := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨B,R,space,o,read⟩ := fseq_collapse_order_l Z hw κ
  have refl : N.CardinalLessOrEqual I κ κ :=
    ZF.exists_inclusionInjection Z I (show N.MemberSubset κ κ from fun _ h => h)
  exact ⟨B,R,space,o,read,ZF.fseq_bound_l I Z hw hk refl space⟩

theorem gh_larson_small_collapse_filter_read (W : N.Models ZF) (Z : M.Models ZF)
    (e : FullMap N M) {w κ B R : N.Domain}
    (hw : N.IsOmega w) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP W)) w κ B)
    (order : ∀ p q, Entry_d N p q R ↔ N.mem p B ∧ N.mem q B ∧ N.MemberSubset q p)
    (nonempty : ∃ x, N.mem x κ) {G : N.Domain → Prop} (g : Generic_d N B R B G)
    {F : M.Domain}
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F (e.map w) (e.map κ))
    (entry : ∀ x a, Entry_d M x a F ↔ ∃ p, G p ∧
      ∃ i y, Entry_d N i y p ∧ e.map i = x ∧ e.map y = a) :
    ∀ p, G p ↔ N.mem p B ∧ M.MemberSubset (e.map p) F := by
  let K := ZF.modelsKP W
  let J := kp_pair_l K
  have edgeIn {p i a} (gp : G p) (ia : Entry_d N i a p) : Entry_d M (e.map i) (e.map a) F :=
    (entry _ _).mpr ⟨p,gp,i,a,ia,rfl,rfl⟩
  intro p
  constructor
  · intro gp
    have pb := (g.proper p gp).1
    obtain ⟨n,nw,np⟩ := (space p).mp pb
    refine ⟨pb,fun y yp => ?_⟩
    obtain ⟨v,vp,rfl⟩ := (e.full p y).mp yp
    obtain ⟨i,a,ia⟩ := np.1.1 v vp
    obtain ⟨r,tag,rF⟩ := edgeIn gp ⟨v,ia,vp⟩
    exact (kpair_unique_l M Z.1 tag (image_kpair_l e.map e.full ia)) ▸ rF
  · rintro ⟨pb,pF⟩
    obtain ⟨n,nw,pn⟩ := (space p).mp pb
    obtain ⟨q,gq,a,na⟩ := fseq_generic_input_l W hw space order g nonempty nw
    have qb := (g.proper q gq).1
    obtain ⟨m,mw,qm⟩ := (space q).mp qb
    have nm := qm.input_mem_of_pairMember na
    apply g.upward q p gq pb ((order q p).mpr ⟨qb,pb,?_⟩)
    intro r rp
    obtain ⟨i,t,it⟩ := pn.1.1 r rp
    have im := (hw.members_areOrdinals K m mw).transitive n nm i (pn.input_mem_of_pairMember ⟨r,it,rp⟩)
    obtain ⟨u,_,iu⟩ := qm.2.2 i im
    have inF : Entry_d M (e.map i) (e.map t) F :=
      ⟨e.map r,image_kpair_l e.map e.full it,
        pF (e.map r) ((image_member_l e.map e.inj e.full).mpr rp)⟩
    have tu := e.inj (fn.1.2 _ _ _ inF (edgeIn gq iu))
    obtain ⟨s,st,sq⟩ := iu
    exact (kpair_unique_l N W.1 (tu.symm ▸ st) it) ▸ sq

section Generic
variable (C : N.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
variable {w κ B R : N.Domain} {G : N.Domain → Prop}
variable (O : Cond_order_d N B R B) (g : Generic_d N B R B G)
local_alias "E" => extension_l N Z B R B G
local_alias "ZE" => preserves_zf_l O Z g
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)

theorem gh_larson_small_collapse_generic_union
    (hw : N.IsOmega w) (space : Fseq_space_d J w κ B)
    (order : ∀ p q, Entry_d N p q R ↔ N.mem p B ∧ N.mem q B ∧ N.MemberSubset q p)
    (nonempty : ∃ x, N.mem x κ) {b : N.Domain} (hb : G b) (e : FullMap N E)
    (hv : ∀ a s, Check_d N b a s → Qval_d N B R B G s (e.map a)) :
    ∃ F, E.IsSetFunctionFromTo JE F (e.map w) (e.map κ) ∧
      E.IsSetSurjectiveOnto JE F (e.map w) (e.map κ) ∧
      (∀ x a, Entry_d E x a F ↔ ∃ p, G p ∧
        ∃ i y, Entry_d N i y p ∧ e.map i = x ∧ e.map y = a) ∧
      ∀ p, G p ↔ N.mem p B ∧ E.MemberSubset (e.map p) F := by
  obtain ⟨F,ff,fo,fe⟩ := fseq_generic_surjection_l Z hw space order g O nonempty hb e.map e.inj e.full hv
  exact ⟨F,ff,fo,fe,gh_larson_small_collapse_filter_read Z ZE e hw space order nonempty g ff fe⟩

/-- In the small collapse the old successor of the collapsed cardinal is
the actual first uncountable ordinal. No external cardinality assumption. -/
theorem gh_larson_small_collapse_first_uncountable {κp b : N.Domain}
    (hw : N.IsOmega w) (old : N.IsHartogsNumber J κp κ)
    (hlt : N.mem w κp) (hκlt : N.mem κ κp)
    (size : N.CardinalLessOrEqual J B κ)
    (hb : G b) (e : FullMap N E)
    (hv : ∀ a s, Check_d N b a s → Qval_d N B R B G s (e.map a))
    {F : E.Domain} (ff : E.IsSetFunctionFromTo JE F (e.map w) (e.map κ))
    (fo : E.IsSetSurjectiveOnto JE F (e.map w) (e.map κ)) :
    E.IsHartogsNumber JE (e.map κp) (e.map w) := by
  have preserved := small_cardinal_l O C g hw hlt hκlt size hb e.map e.inj e.full hv
    (old.isCardinal Z J)
  have we := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  obtain ⟨h,hi,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal ZE JE
    (we.isOrdinal (ZF.modelsKP ZE)) ff fo
  refine ZF.hartogs_bound_l JE ZE preserved.1 ?_
    (ZF.cardinal_not_le_member_l JE ZE preserved (e.mem.mpr hlt))
  intro α hm
  obtain ⟨a,am,rfl⟩ := (e.full κp α).mp hm
  obtain ⟨p,hp⟩ := (old.2 a (old.1.mem am)).mp am
  exact ZF.exists_compositionInjection ZE JE (image_injection_l e.map e.inj e.full hp) hi

end Generic

#print axioms gh_larson_small_collapse_order
#print axioms gh_larson_small_collapse_filter_read
#print axioms gh_larson_small_collapse_generic_union
#print axioms gh_larson_small_collapse_first_uncountable
end UltimateL.Intro.RankMarker
