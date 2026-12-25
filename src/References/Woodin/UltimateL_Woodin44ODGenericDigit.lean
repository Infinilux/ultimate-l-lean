import UltimateL_Woodin44ODFrameRead

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Sealing
variable {N M : Structure.{0}} (W : N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

include W
/-- For every native input digit, every coordinate filter genuinely
generic over the local Jensen ground accepts precisely one value
cylinder. The cylinder code is the *same* one as in the nice names. -/
theorem gh_cj_generic_one_digit {p w X I₀ S : N.Domain}
    (loc : Baire_d I w X) (c : GhCjCodePool W p X I₀)
    (edge : ∀ i j, Entry_d N i j S ↔ N.mem i I₀ ∧ N.mem j I₀ ∧ GhCjStronger W p i j)
    {F : N.Domain → Prop} (g : Generic_d N I₀ S I₀ F) {n : N.Domain} (nw : N.mem n w) :
    ∃ m, N.mem m w ∧ (∃ k, F k ∧ GhCjDigitCode W p X n m k) ∧
      ∀ m' k, F k → GhCjDigitCode W p X n m' k → m'=m := by
  have ox := ob_of_od_l W p (gh_baire_od W loc)
  obtain ⟨C,hC,cc,pts⟩ := gh_vopenka_hod_coded_filters W ox
  have eC : C=I₀ := W.1.eq_of_same_members C I₀ fun t => (cc t).trans (c t).symm
  subst C
  obtainₛ V,vs := ⟪r ∈ I₀ | ∃ m ∈ w, ∃ k ∈ I₀, GhCjDigitCode(p,X,n,m,k) ∧ GhCjStronger(p,r,k)⟫ using I
  have dense (i) (ii : N.mem i I₀) :
      ∃ k, N.mem k V ∧ GhCjStronger W p k i := by
    obtain ⟨A,cond,ai⟩ := (c i).mp ii
    obtain ⟨y,ya,_⟩ := cond.2.2
    have yx := cond.2.1 _ ya
    obtain ⟨Y,yr,_⟩ := pts y yx
    have yf := gh_cj_point_filter W ox yx c yr
    obtain ⟨m,mw,ym⟩ := ((loc.2 y).mp yx).2.2 n nw
    obtain ⟨k,ki,kc,_⟩ := gh_cj_digit_cylinder W loc c nw mw
    obtain ⟨r,ry,ri,rk⟩ := yf.directed _ _ ((yr i).mpr ⟨ii,A,ai,ya⟩)
      ((gh_cj_point_digit_name W kc ki yx yr).mpr ym)
    exact ⟨r,(vs r).mpr ⟨yf.proper _ ry,m,mw,k,ki,kc,rk⟩,ri⟩
  obtain ⟨i,ig⟩ := g.inhabited
  obtain ⟨r,rg,rv⟩ := g.meets i ig V (by
    intro t ti
    obtain ⟨k,kv,kt⟩ := dense t ti.1
    have ki := ((vs k).mp kv).1
    exact ⟨k,⟨ki,fun eq => KP.mem_irrefl_d (ZF.modelsKP W) I₀ (eq ▸ ki),
      (edge _ _).mpr ⟨ki,ti.1,kt⟩⟩,kv⟩)
  obtain ⟨ri,m,mw,k,ki,kc,rk⟩ := (vs r).mp rv
  have kg := g.upward r k rg ki ((edge _ _).mpr ⟨ri,ki,rk⟩)
  refine ⟨m,mw,⟨k,kg,kc⟩,?_⟩
  rintro m' b bg bc
  have fil := gh_cj_from_generic W g edge
  obtain ⟨t,tg,tk,tb⟩ := fil.directed _ _ kg bg
  obtain ⟨V,vc,vi⟩ := (c t).mp (fil.proper _ tg)
  obtain ⟨z,zv,_⟩ := vc.2.2
  have atz {k' m₀} (dc : GhCjDigitCode W p X n m₀ k') (less : GhCjStronger W p t k') : Rd_entry_d n m₀ z := by
    obtain ⟨A,ar,ac⟩ := dc
    obtain ⟨A',B',a',b',sub⟩ := less
    have e₁ : A'=V := ob_eval_unique_l I W a'.1 vi.1
    have e₂ : B'=A := ob_eval_unique_l I W b'.1 ac.1
    exact ((ar z).mp (e₂ ▸ sub z (e₁.symm ▸ zv))).2
  exact ((loc.2 z).mp (vc.2.1 _ zv)).1.2 n m' m (atz bc tb) (atz kc tk)

#print axioms gh_cj_generic_one_digit
end UltimateL.Intro.RankMarker
