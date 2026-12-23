import UltimateL_WoodinGHVoteChartedBoundary
import UltimateL_WoodinGHPrincipalRows
import UltimateL_WoodinGHSuslinNarrow

/-! The pool of all countably complete ultrafilters on finite powers of a
countable alphabet has an actual internal real enumeration in ZF. Thus the
Wilson/Martin conversion needs neither a supplied measure catalog nor even
a tree for the complement in this case. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R D X U P E θ h : M.Domain}

theorem gh_principal_of_injected_domain (inj : M.IsSetInjectionFromTo J h D w)
    (sub : M.MemberSubset X D) (u : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U) :
    ∃ a, M.mem a X ∧ GhPrincipal X a U := by
  obtainₛ B,pow := ⟪𝒫(X)⟫
  apply Classical.byContradiction
  intro absent
  have no a (ax : M.mem a X) (p : GhPrincipal X a U) : False := absent ⟨a,ax,p⟩
  obtainₛ (point) f,ff,get := ⟪i ∈ w ↦ C ∈ U | ∀ d, d ∈ C ↔ d ∈ X ∧ ¬ rd_entry0_sat_l(d,i,h)⟫ using J
  case value =>
    intro i _
    obtainₛ A,pos := ⟪d ∈ X | rd_entry0_sat_l(d,i,h)⟫ using J
    obtainₛ C,cut := ⟪d ∈ X | d ∉ A⟫
    have small : M.MemberSubset A X := fun d da => ((pos d).mp da).1
    have cu := (maximal_decides_d K pow u small cut).resolve_left (by
      intro au
      obtain ⟨a,aa⟩ := u.2.1 A au
      have one d (da : M.mem d A) : d = a := inj.2 _ _ i ((pos d).mp da).2 ((pos a).mp aa).2
      apply no a (small a aa)
      intro T
      refine ⟨fun tu => ⟨u.1.1 T tu,?_⟩,fun ⟨tx,at'⟩ =>
        u.1.2.2.1 A T au (fun d da => (one d da) ▸ at') tx⟩
      obtain ⟨V,vu,va,vt⟩ := u.1.2.2.2 A T au tu
      obtain ⟨b,bv⟩ := u.2.1 V vu
      exact (one b (va b bv)) ▸ vt b bv)
    have spec d : M.mem d C ↔ M.mem d X ∧ ¬ Rd_entry_d d i h := by
      rw [cut d,pos d]
      exact ⟨fun ⟨dx,m⟩ => ⟨dx,fun e => m ⟨dx,e⟩⟩,fun ⟨dx,m⟩ => ⟨dx,fun e => m e.2⟩⟩
    exact ⟨C,cu,spec,fun T b => Z.1.eq_of_same_members _ _ fun d => (spec d).trans (b d).symm⟩
  obtain ⟨a,ax,all⟩ := cc f (fn0_of_function_l K ff)
  obtain ⟨i,iw,ai⟩ := inj.1.2.2 a (sub a ax)
  obtain ⟨C,_,iC⟩ := ff.2.2 i iw
  exact ((((get i C).mp iC).2 a).mp (all i C iw iC)).2 ai

theorem gh_measure_cover_countable (real : Baire_d J w R) (count : M.CardinalLessOrEqual J P w) :
    GhMeasureCover Z w R P := by
  obtain ⟨D,words⟩ := ZF.fseq_space_exists_l J Z real.1 P
  obtain ⟨h,inj⟩ := ZF.countable_fseq_l J Z real.1 count words
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtainₛ S,pow := ⟪𝒫(D)⟫
  obtainₛ A,all := ⟪𝒫(S)⟫
  obtainₛ H,un := ⟪R ∪ A⟫
  obtainₛ L,rel,read := ⟪r,U ∈ H | r ∈ R ∧ ∃ i ∈ w,
    rd_entry0_sat_l(z,i,r) ∧ ∃ t ∈ D, rd_entry0_sat_l(t,i,h) ∧ ∃ n ∈ w,
      Fn0_d(n,P,t) ∧ ∃ X, Rq_words_d(n,P,X) ∧ GhPrincipal(X,t,U)⟫ using J
  refine ⟨L,⟨rel.1,?_⟩,?_⟩
  · intro r u v ru rv
    obtain ⟨_,_,rr,i,_,ri,t,_,ti,n,_,nt,X,xs,one⟩ := (read r u).mp ru
    obtain ⟨_,_,_,j,_,rj,s,_,sj,m,_,ms,Y,ys,two⟩ := (read r v).mp rv
    obtain rfl := ((real.2 r).mp rr).1.2 _ _ _ ri rj
    obtain rfl := inj.2 t s i ti sj
    obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K nt).2.1 (fn0_function_l K ms).2.1
    obtain rfl := Z.1.eq_of_same_members X Y fun a => (xs a).trans (ys a).symm
    exact Z.1.eq_of_same_members u v fun a => (one a).trans (two a).symm
  · rintro n nw U ⟨X,xs,u,cc⟩
    have sub := gh_words_inside Z words nw xs
    obtain ⟨t,tx,one⟩ := gh_principal_of_injected_domain Z inj sub u cc
    have td := sub t tx
    obtain ⟨i,iw,ti⟩ := inj.1.2.2 t td
    obtain ⟨r,rf,val⟩ := ZF.exists_constantFunction Z J (source := w) iw
    have rr := (real.2 r).mpr rf
    have ua := (all U).mpr fun B bu => (pow B).mpr fun b bb => sub b (u.1.1 B bu b bb)
    exact ⟨r,rr,(read r U).mpr ⟨(un r).mpr (.inl rr),(un U).mpr (.inr ua),
      rr,i,iw,(val z i).mpr ⟨zw,rfl⟩,t,td,ti,n,nw,(xs t).mp tx,X,xs,one⟩⟩

theorem gh_countable_tree_presented (real : Baire_d J w R) (ad : AD_d J)
    (dc : Dc_d J w) (th : Theta J R θ) (pt : M.mem P θ) (count : M.CardinalLessOrEqual J P w)
    (er : M.MemberSubset E R) (proj : GhOrdinaryProjection Z w P E) :
    GhPresented Z w R θ E := by
  obtain ⟨Q,F,T,pair,fs,tr,pass⟩ := proj
  exact gh_wilson_tree Z dc real ad th pt pair fs (gh_measure_cover_countable Z real count) er tr pass

#print axioms gh_principal_of_injected_domain
#print axioms gh_measure_cover_countable
#print axioms gh_countable_tree_presented
end UltimateL.Intro.RankMarker
