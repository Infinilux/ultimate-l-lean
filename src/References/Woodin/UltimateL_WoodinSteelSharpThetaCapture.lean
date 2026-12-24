import UltimateL_WoodinRemark44DownwardJensen
import UltimateL_WoodinRemark44JensenCover
import UltimateL_WoodinCodedCut
import YesMetaZFC.SetTheory.InnerModel.Relative.RealCapture

/-! Real-set capture below Θ in the actual universe L(C,ℝ), in ZF.
The collapse is surjected by the reals; neither AC nor regularity of Θ is used. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option maxHeartbeats 3000000 in
theorem native_real_captured_below_theta {w R C S θ A : M.Domain} (real : Baire_d I w R)
    (cr : M.MemberSubset C R) (seed : Seed (M:=M) C R S) (whole : ∀ x, La_d S x)
    (th : Theta I R θ) (ar : M.MemberSubset A R) :
    ∃ α X, M.mem α θ ∧ Relative.Ja_value_d S α X ∧ M.mem A X := by
  obtain ⟨f,ff,fo⟩ := seed_surjected_by_reals Z real cr seed
  obtain ⟨T,ins,g,gf,go⟩ := real_cover_insert Z (a:=S) real ff fo
  obtain ⟨P,ins',h,hf,ho⟩ := real_cover_insert Z (a:=A) real gf go
  have ts : M.MemberSubset S P := fun x hx => (ins' x).mpr (.inl ((ins x).mpr (.inl hx)))
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have tp : M.TransitiveSet P := by
    intro x hx y hy
    rcases (ins' x).mp hx with hx|rfl
    · exact ((ins x).mp hx).elim (fun xs => ts _ (seed.transitive x xs y hy)) (fun e => ts _ (e ▸ hy))
    · exact ts _ (seed.transitive R rs y (ar y hy))
  have sp := (ins' S).mpr (.inl ((ins S).mpr (.inr rfl)))
  have ap := (ins' A).mpr (.inr rfl)
  obtain ⟨v,wit⟩ := (la_witness_l S Z.1 A).mp (whole A)
  obtainₛ D,pair := ⟪{P,v}⟫
  obtain ⟨ρ,V,rank,dv⟩ := ZF.v_cover_l I Z D
  have vt := v_transitive_l I rank
  have pV := vt D dv P ((pair P).mpr (.inl rfl))
  have vV := vt D dv v ((pair v).mpr (.inr rfl))
  obtain ⟨c,L,src,rel⟩ := smdl_membership_l I Z ⟨S,vt P pV S sp⟩
  let model : Smem_d I c V L := ⟨src,rel⟩
  obtain ⟨C₀,codes⟩ := scode_exists_l I Z real.1
  obtain ⟨t,k,b,i,_,sz,_,_⟩ := source_compile_l I Z real.1 (.falsum : Formula 1 0)
    (by simp only [Definitional.Formula.FreeClosed])
  obtain ⟨B,d,Q,into,⟨γ,γF,γO⟩,sub,el⟩ := real_elementary_hull_surj Z real seed.transitive ff fo
    src codes ⟨t,(codes t).mpr ⟨k,b,i,sz⟩⟩ (fun x _ => whole x) (vt P pV) sp ⟨h,hf,ho⟩
  obtain ⟨C₁,F,j,c',R',ct,iso,_,read,target,map⟩ := selem_collapse_l Z real.1 vt model sub el
  have pre x (xp : M.mem x P) : ∃ y, Rd_entry_d y x j := by
    obtain ⟨y,_,xy⟩ := iso.function.2.1 x (into x xp)
    exact ⟨y,(read x y).mpr xy⟩
  obtain ⟨_,fix⟩ := mem_embedding_fixed_l Z ct map.1
    (fun _ _ _ _ a b => map.member_l I Z real.1 target model a b) tp pre
  let ξ : Env M 2 := ⟨Fin.cases S (fun _ => A),fun _ => S⟩
  let φ := la0_m (.bound 1 : Term 3) .newest (.bound 2)
  have hc : φ.FreeClosed := la0_m_freeClosed _ _ _ rfl rfl rfl
  have move := map.exists_delta_l Z real.1 ct vt target model φ hc (la0_delta_l ..) ξ ξ
    (Fin.cases (fix S sp) (fun _ => fix A ap))
  have hwit := (la0_sat_l K (ξ.push v) (.bound 1) .newest (.bound 2)).mpr wit
  obtain ⟨v',vc,hs⟩ := move.mpr ⟨v,vV,hwit⟩
  obtain ⟨a,X,av,_,oa,ax,D',G,cert,aD,aX⟩ :=
    (la0_sat_l K (ξ.push v') (.bound 1) .newest (.bound 2)).mp hs
  have ac := ct v' vc a av
  have bij := iso.bijection_l K
  obtainₛ q,qF,graph := ⟪F ∘ γ⟫ via γF,bij.1.1
  have qO : M.IsSetSurjectiveOnto I q R C₁ := by
    intro y hy
    obtain ⟨z,zb,zy⟩ := bij.2 y hy
    obtain ⟨r,rr,rz⟩ := γO z zb
    exact ⟨r,rr,(graph r y).mpr ⟨rr,z,rz,zy⟩⟩
  have no := surjection_excludes_theta Z th qF qO
  have lt : M.mem a θ := by
    rcases KP.ordinal_trichotomy_l K oa th.1 with rfl|lt|gt
    · exact (no (ct a ac)).elim
    · exact lt
    · exact (no (ct θ (ct a ac θ gt))).elim
  exact ⟨a,X,lt,(rc_value_sat_l Z.1 ..).mpr ⟨v',D',G,cert,aD,aX⟩,ax⟩

theorem native_real_in_stage_above_theta {w R C S θ κ X : M.Domain} (real : Baire_d I w R)
    (cr : M.MemberSubset C R) (seed : Seed (M:=M) C R S) (whole : ∀ x, La_d S x)
    (th : Theta I R θ) (le : M.MemberSubset θ κ) (stage : Relative.Ja_value_d S κ X) :
    ∀ A, M.MemberSubset A R → M.mem A X := by
  intro A ar
  obtain ⟨a,Y,at',lev,ay⟩ := native_real_captured_below_theta Z real cr seed whole th ar
  exact Relative.ja_mono_l S (ZF.models_kpi_l Z)
    (fun t ht => le t (th.1.transitive a at' t ht)) lev stage A ay

#print axioms native_real_captured_below_theta
#print axioms native_real_in_stage_above_theta
end UltimateL.Intro.RankMarker.SteelCaseTwo
