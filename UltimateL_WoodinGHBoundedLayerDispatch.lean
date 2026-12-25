import UltimateL_WoodinGHBoundedLayerNative

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


set_predicate GhLayerAt / ghLayerAt_m (w f g R b G e P Q H z y) in M :=
  ⟪∃ p ∈ P, ∃ r ∈ R, ∃ a ∈ Q, kpair0_sat_l(a,p,r) ∧
    rd_entry0_sat_l(a,y,H) ∧ GhOrdinalPack(w,f,g,R,b,G,e,z,p,r)⟫

theorem gh_layer_at_delta {n} (w f g R b G e P Q H z y : Term n) :
    (ghLayerAt_m w f g R b G e P Q H z y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (gh_ordinal_pack_delta ..)))))

set_predicate GhLayerRowDispatch / ghLayerRowDispatch_m (w f g R b G e P Q H C S z y) in M :=
  ⟪(y ∈ C ∧ GhLayerAt(w,f,g,R,b,G,e,P,Q,H,z,y)) ∨
    ((¬ ∃ u ∈ C, GhLayerAt(w,f,g,R,b,G,e,P,Q,H,z,u)) ∧ y = S)⟫

theorem gh_layer_row_dispatch_delta {n} (w f g R b G e P Q H C S z y : Term n) :
    (ghLayerRowDispatch_m w f g R b G e P Q H C S z y).IsDelta0 :=
  .disj (.conj (.mem ..) (gh_layer_at_delta ..))
    (.conj (.neg (.existsMem _ (gh_layer_at_delta ..))) (.atom ..))

include Z in
set_option maxHeartbeats 2400000 in
/-- The same packed rows used for the diagonal argument also give
a *total* real enumeration of the level inside U. No countable
choice or global choice in U is used. -/
theorem gh_layer_table_surjection
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (fn : M.IsSetFunctionFromTo J F R η) (onto : M.IsSetSurjectiveOnto J F R η)
    (tr : M.TransitiveSet S) (lim : M.IsLimitOrdinal β) (lev : Ja_d (M:=M) S β U)
    (ru : M.mem R U) (bu : M.mem b U) (cu : M.mem C U) (sc : M.mem S C)
    (tab : GhFiniteTable Z R b C U w)
    (gu : M.mem G U) (read : GhPrefixReads (M:=M) R F G b) (sub : M.MemberSubset b η) :
    ∃ D, M.mem D U ∧ M.IsSetFunctionFromTo J D R C ∧ M.IsSetSurjectiveOnto J D R C := by
  obtain ⟨P,H,pu,space,hu,covers,unique⟩ := tab
  have tu := ja_transitive_l S P₀ tr lev.2
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨Q,qu,prod⟩ := gh_club_product Z rud pu ru
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  obtain ⟨e,_,ew⟩ := real.1.1.1
  have eu := tu w wu e ew
  have fu := tu R ru f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gv := tu R ru g ((real.2 g).mpr (fn0_function_l K idx.snd))
  have su := tu C cu S sc
  have single z y y' (left : GhLayerAt (M:=M) w f g R b G e P Q H z y)
      (right : GhLayerAt (M:=M) w f g R b G e P Q H z y') : y = y' := by
    obtain ⟨p,_,r,rr,a,_,apr,ay,pack⟩ := left
    obtain ⟨q,_,s,sr,d,_,dqs,dy,pack'⟩ := right
    obtain ⟨rfl,rfl⟩ := gh_ordinal_pack_unique Z real idx fn read rr sr pack pack'
    obtain rfl := J.unique apr dqs
    exact unique _ _ _ _ _ apr ay dy
  obtainₛ (point) D,df,law := ⟪z ∈ R ↦ y ∈ C | GhLayerRowDispatch(w,f,g,R,b,G,e,P,Q,H,C,S,z,y)⟫ using J
  case value =>
    intro z _
    by_cases hit : ∃ y, M.mem y C ∧ GhLayerAt (M:=M) w f g R b G e P Q H z y
    · obtain ⟨y,yc,ok⟩ := hit
      refine ⟨y,yc,.inl ⟨yc,ok⟩,?_⟩
      rintro t (⟨_,other⟩|⟨bad,_⟩)
      · exact single z y t ok other
      · exact (bad ⟨y,yc,ok⟩).elim
    · refine ⟨S,sc,.inr ⟨hit,fun _ => Iff.rfl⟩,?_⟩
      rintro t (⟨tc,ok⟩|⟨_,eq⟩)
      · exact (hit ⟨t,tc,ok⟩).elim
      · exact (Z.1.eq_of_same_members t S eq).symm
  have surj : M.IsSetSurjectiveOnto J D R C := by
    intro y yc
    obtain ⟨p,pp,r,rr,a,apr,ay⟩ := covers y yc
    obtain ⟨n,nw,pf⟩ := (space p).mp pp
    obtain ⟨z,zr,pack⟩ := gh_ordinal_pack_exists Z real idx onto read rr ew sub nw pf
    exact ⟨z,zr,(law z y).mpr ⟨zr,.inl ⟨yc,p,pp,r,rr,a,(prod a).mpr ⟨p,pp,r,rr,apr⟩,apr,ay,pack⟩⟩⟩
  let φ : Delta0BinarySchema 12 := {
    code := closedₛ ghLayerRowDispatch_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 1) .newest
    delta0 := deltaₛ gh_layer_row_dispatch_delta .. }
  let ρ : Env M 12 := ⟨fun i => [w,f,g,R,b,G,e,P,Q,H,C,S].get i,fun _ => w⟩
  have vals : ∀ i, M.mem (ρ.bound i) U := Fin.cases wu (Fin.cases fu (Fin.cases gv (Fin.cases ru (Fin.cases bu (Fin.cases gu (Fin.cases eu (Fin.cases pu (Fin.cases qu (Fin.cases hu (Fin.cases cu (Fin.cases su (fun i => i.elim0))))))))))))
  obtain ⟨V,vu,cut⟩ := gh_sliding_relation Z lim tr lev φ ρ ru cu vals
  refine ⟨D,gh_sliding_trim Z lim tr lev ru cu vu df ?_,df,surj⟩
  intro y yc z zr
  rw [cut,and_iff_right zr,and_iff_right yc]
  refine Iff.trans ?_ ((law z y).trans (and_iff_right zr)).symm
  simp only [φ,schema_eval,ghLayerRowDispatch_sat_l Z.1]
  rfl

#print axioms gh_layer_row_dispatch_delta
#print axioms gh_layer_table_surjection
end UltimateL.Intro.RankMarker
