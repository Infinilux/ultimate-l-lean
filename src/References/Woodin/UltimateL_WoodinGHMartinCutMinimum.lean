import UltimateL_WoodinGHMartinCutOrder
import UltimateL_WoodinGHMartinLexAlphabet

/-! Canonical leftmost membership survives truncation at the true
first exit. It is essential that the domain cut is taken on the same
gate for both words: one proper cut cannot be a prefix of the other
without an earlier exit. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Descriptive Internal LargeCardinal
open UltimateL.Intro.WeakCollapse UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1900000 in
theorem gh_ms_leftmost_cut_le {w δ Q H T G n c a b p u v : M.Domain}
    (hw : M.IsOmega w) (ord : M.IsOrdinal δ) (pair : M.IsCartesianProduct J Q w δ)
    (left : GhMSLeftWitness Z w δ Q H T c a)
    (candidate : M.IsSetFunctionFromTo J p w Q ∧ Branch_d H T p ∧ M.IsLeftFunctionProjection J c p w w)
    (right : M.IsRightFunctionProjection J b p w δ)
    (ac : GhMSCut (M:=M) w δ G n a u) (bc : GhMSCut (M:=M) w δ G n b v) :
    GhMSCutLex (M:=M) w u v := by
  let ow := hw.isOrdinal K
  obtain ⟨m,mw,uf,ua,no,early⟩ := ac
  obtain ⟨l,lw,vf,vb,no',early'⟩ := bc
  obtain ⟨q,qleft,aright⟩ := left
  have ain := (ds_restrict_iff_l J (fn0_function_l K uf) aright.1.1).mpr ua
  have bin := (ds_restrict_iff_l J (fn0_function_l K vf) right.1.1).mpr vb
  obtainₛ D,dr := ⟪i ∈ w | ∃ a b, rd_entry0_sat_l(i,a,u) ∧
    rd_entry0_sat_l(i,b,v) ∧ ¬ (a = b)⟫ using J
  by_cases ne : ∃ i, M.mem i D
  · obtain ⟨i,iD,min⟩ := KP.mem_minimal_exists_d K ne
    obtain ⟨iw,r,s,ir,is',neq⟩ := (dr i).mp iD
    have im := (uf.bound_l ir).1
    have il := (vf.bound_l is').1
    have cutnear : GhAgree (M:=M) i u v := by
      intro k ki a
      have km := (ow.mem mw).transitive i im k ki
      have kl := (ow.mem lw).transitive i il k ki
      constructor
      · intro ka
        obtain ⟨b,_,kb⟩ := vf.2.1 k kl
        have eq : a=b := Classical.byContradiction
          (fun no => min k ((dr k).mpr ⟨ow.transitive i iw k ki,a,b,ka,kb,no⟩) ki)
        exact eq.symm ▸ kb
      · intro ka
        obtain ⟨b,_,kb⟩ := uf.2.1 k km
        have eq : b=a := Classical.byContradiction
          (fun no => min k ((dr k).mpr ⟨ow.transitive i iw k ki,b,a,kb,ka,no⟩) ki)
        exact eq ▸ kb
    have near : GhAgree (M:=M) i a b := by
      intro k ki d
      have km := (ow.mem mw).transitive i im k ki
      have kl := (ow.mem lw).transitive i il k ki
      exact ((ain.2 k d).trans (and_iff_right km)).symm.trans
        ((cutnear k ki d).trans ((bin.2 k d).trans (and_iff_right kl)))
    have pas : ∀ k, M.mem k i → ∀ z, Rd_entry_d k z q → Rd_entry_d k z p := by
      intro k ki z kz
      obtain ⟨d,_,e,_,zde⟩ := (pair z).mp (qleft.1.1.output_mem_of_pairMember kz)
      have kd := (qleft.1.2.2.2 k d).mpr ⟨z,e,kz,zde⟩
      have ke := (aright.2 k e).mpr ⟨z,d,kz,zde⟩
      obtain ⟨z',e',kz',zd'e'⟩ := (candidate.2.2.2 k d).mp kd
      obtain ⟨z'',d',kz'',zd'e⟩ := (right.2 k e).mp ((near k ki e).mp ke)
      have equ : z'' = z' := candidate.1.1.2 _ _ _ kz'' kz'
      obtain ⟨_,ee⟩ := J.injective (equ ▸ zd'e) zd'e'
      have z'z : z'=z := J.unique (ee.symm ▸ zd'e') zde
      exact z'z ▸ kz'
    have ar := ((ain.2 i r).mp ir).2
    have bs := ((bin.2 i s).mp is').2
    obtain ⟨z,d,iz,zdr⟩ := (aright.2 i r).mp ar
    obtain ⟨z',d',iz',zd's⟩ := (right.2 i s).mp bs
    have id : Rd_entry_d i d c := (qleft.1.2.2.2 i d).mpr ⟨z,r,iz,zdr⟩
    have id' : Rd_entry_d i d' c := (candidate.2.2.2 i d').mpr ⟨z',s,iz',zd's⟩
    have ed : d'=d := qleft.1.2.2.1.1.2 _ _ _ id' id
    have blocked := qleft.2 i iw d z r iz zdr p candidate pas z' s iz' (ed ▸ zd's)
    rcases ord.compare_eq_l Z.1 (aright.1.output_mem_of_pairMember ar) (right.1.output_mem_of_pairMember bs)
      with eq|rs|sr
    · exact (neq eq).elim
    · exact .inr ⟨i,iw,cutnear,r,s,ir,is',rs⟩
    · exact (blocked sr).elim
  · have same {k r s : M.Domain} (kr : Rd_entry_d k r u) (ks : Rd_entry_d k s v) : r=s :=
      Classical.byContradiction fun no => ne ⟨k,(dr k).mpr ⟨ow.transitive m mw k (uf.bound_l kr).1,r,s,kr,ks,no⟩⟩
    rcases ow.compare_eq_l Z.1 mw lw with eq | ml | lm
    · subst l
      left
      have eq : u = v := by
        apply Fn0_d.ext_l Z.1 uf vf
        intro k km
        obtain ⟨r,_,kr⟩ := uf.2.1 k km
        obtain ⟨s,_,ks⟩ := vf.2.1 k km
        exact ⟨r,kr,(same kr ks).symm ▸ ks⟩
      exact eq ▸ fun _ => Iff.rfl
    · exfalso
      have sub : M.MemberSubset u b := by
        intro e ee
        obtain ⟨k,km,r,_,pair'⟩ := uf.1 e ee
        obtain ⟨s,_,ks⟩ := vf.2.1 k ((ow.mem lw).transitive m ml k km)
        have eq := same ⟨e,pair',ee⟩ ks
        obtain ⟨e',ep,em⟩ : Rd_entry_d k r v := eq.symm ▸ ks
        exact J.unique ep pair' ▸ vb e' em
      exact no (early' m ml u ⟨uf,sub⟩)
    · exfalso
      have sub : M.MemberSubset v a := by
        intro e ee
        obtain ⟨k,kl,s,_,pair'⟩ := vf.1 e ee
        obtain ⟨r,_,kr⟩ := uf.2.1 k ((ow.mem mw).transitive l lm k kl)
        have eq := same kr ⟨e,pair',ee⟩
        obtain ⟨e',ep,em⟩ : Rd_entry_d k s u := eq ▸ kr
        exact J.unique ep pair' ▸ ua e' em
      exact no' (early l lm v ⟨vf,sub⟩)

include Z in
set_option maxHeartbeats 1200000 in
theorem gh_ms_cut_strict_no_reverse {w δ n m u v : M.Domain}
    (hw : M.IsOmega w) (ord : M.IsOrdinal δ)
    (uf : Fn0_d n δ u) (vf : Fn0_d m δ v)
    (strict : GhMSWordStrict (M:=M) w u v) :
    ¬ GhMSCutLex (M:=M) w v u := by
  obtain ⟨i,iw,near,a,b,ia,ib,ab⟩ := strict
  rintro (eq | ⟨j,jw,close,c,d,jc,jd,cd⟩)
  · have e : v=u := Z.1.eq_of_same_members v u eq
    have eb : a=b := (fn0_function_l K uf).1.2 _ _ _ ia (e ▸ ib)
    exact KP.mem_irrefl_d K b (eb ▸ ab)
  · let ow := hw.isOrdinal K
    rcases ow.compare_eq_l Z.1 iw jw with eq | ij | ji
    · have ebc : b=c := (fn0_function_l K vf).1.2 _ _ _ (eq ▸ ib) jc
      have ead : a=d := (fn0_function_l K uf).1.2 _ _ _ (eq ▸ ia) jd
      have ba : M.mem b a := ebc.symm ▸ ead.symm ▸ cd
      exact KP.mem_irrefl_d K a ((ord.mem (uf.bound_l ia).2).transitive b ba a ab)
    · have eq : b=a := (fn0_function_l K uf).1.2 _ _ _ ((close i ij b).mp ib) ia
      exact KP.mem_irrefl_d K a (eq ▸ ab)
    · have eq : d=c := (fn0_function_l K vf).1.2 _ _ _ ((near j ji d).mp jd) jc
      exact KP.mem_irrefl_d K c (eq ▸ cd)

#print axioms gh_ms_leftmost_cut_le
#print axioms gh_ms_cut_strict_no_reverse
end UltimateL.Intro.RankMarker
