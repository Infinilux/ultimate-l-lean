import UltimateL_Woodin44ODGenericDigit
import UltimateL_Woodin44ODActualPoint
import UltimateL_Woodin44ODHodFrame

/-! A coordinate filter is read by an actual set-separation in the
ambient universe. Local genericity proves this set is a genuine Baire
real, not just a consistently read finite prefix. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Sealing
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_predicate GhCjDecode / ghCjDecode_m (Y D H t) in M using (Extensional M) :=
  ⟪∀ x, x ∈ t ↔ x ∈ Y ∧ ∃ k ∈ H, rd_entry0_sat_l(x,k,D)⟫

include Z in
theorem gh_cj_decode_exists (Y D H : M.Domain) : ∃ t, GhCjDecode (M:=M) Y D H t := by
  obtainₛ t,rd := ⟪x ∈ Y | ∃ k ∈ H, rd_entry0_sat_l(x,k,D)⟫
  exact ⟨t,rd⟩

include W Z
theorem gh_cj_decode_equiv {Y D P : N.Domain} {H t : M.Domain}
    (sub : M.MemberSubset H (e.map P)) :
    GhCjDecode (M:=M) (e.map Y) (e.map D) H t ↔ GhCjActivated e Y D (fun k => M.mem (e.map k) H) t := by
  have ent (d k) := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 d k D
  constructor
  · intro dec u
    refine (dec u).trans ⟨?_,?_⟩
    · rintro ⟨uy,k,kh,uk⟩
      obtain ⟨d,dy,rfl⟩ := (e.full Y u).mp uy
      obtain ⟨c,_,rfl⟩ := (e.full P k).mp (sub k kh)
      exact ⟨d,c,dy,kh,(ent d c).mpr uk,rfl⟩
    · rintro ⟨d,c,dy,ch,dk,rfl⟩
      exact ⟨e.mem.mpr dy,e.map c,ch,(ent d c).mp dk⟩
  · intro act u
    refine (act u).trans ⟨?_,?_⟩
    · rintro ⟨d,c,dy,ch,dk,rfl⟩
      exact ⟨e.mem.mpr dy,e.map c,ch,(ent d c).mp dk⟩
    · rintro ⟨uy,k,kh,uk⟩
      obtain ⟨d,dy,rfl⟩ := (e.full Y u).mp uy
      obtain ⟨c,_,rfl⟩ := (e.full P k).mp (sub k kh)
      exact ⟨d,c,dy,kh,(ent d c).mpr uk,rfl⟩

theorem gh_cj_decoded_real {w X p I₀ S Y D : N.Domain}
    (loc : Baire_d I w X) (digits : N.IsCartesianProduct I Y w w)
    (codes : GhCjCodePool W p X I₀) (table : GhCjActualNameTable W p w X D)
    (edge : ∀ i j, Entry_d N i j S ↔ N.mem i I₀ ∧ N.mem j I₀ ∧ GhCjStronger W p i j)
    {H t R : M.Domain} (real : Baire_d J (e.map w) R) (sub : M.MemberSubset H (e.map I₀))
    (g : Generic_d N I₀ S I₀ (fun a => M.mem (e.map a) H))
    (dec : GhCjDecode (M:=M) (e.map Y) (e.map D) H t) : M.mem t R := by
  let F := fun a => M.mem (e.map a) H
  have rd := (gh_cj_decode_equiv W Z e sub).mp dec
  have form (z) : M.mem z t ↔ ∃ n m k, N.mem n w ∧ N.mem m w ∧ F k ∧ GhCjDigitCode W p X n m k ∧
      KPair_d M z (e.map n) (e.map m) := by
    constructor
    · intro h
      obtain ⟨d,k,_,fk,dk,im⟩ := (rd _).mp h
      obtain ⟨n,m,nw,mw,pair,dc⟩ := (gh_cj_digit_table_entry W table).mp dk
      exact ⟨n,m,k,nw,mw,fk,dc,im ▸ image_kpair_l e.map e.full pair⟩
    · rintro ⟨n,m,k,nw,mw,fk,dc,zp⟩
      obtain ⟨d,dp⟩ := I.total n m
      exact (rd _).mpr ⟨d,k,(digits d).mpr ⟨n,nw,m,mw,dp⟩,fk,
        (gh_cj_digit_table_entry W table).mpr ⟨n,m,nw,mw,dp,dc⟩,J.unique (image_kpair_l e.map e.full dp) zp⟩
  apply (real.2 t).mpr
  apply fn0_function_l (ZF.modelsKP Z)
  refine ⟨?_,?_,?_⟩
  · intro z zt
    obtain ⟨n,m,_,nw,mw,_,_,zp⟩ := (form z).mp zt
    exact ⟨_,e.mem.mpr nw,_,e.mem.mpr mw,zp⟩
  · intro z zw
    obtain ⟨n,nw,rfl⟩ := (e.full w z).mp zw
    obtain ⟨m,mw,⟨k,fk,dc⟩,_⟩ := gh_cj_generic_one_digit W loc codes edge g nw
    obtain ⟨d,dp⟩ := J.total (e.map n) (e.map m)
    exact ⟨e.map m,e.mem.mpr mw,d,dp,(form _).mpr ⟨n,m,k,nw,mw,fk,dc,dp⟩⟩
  · rintro z _ x _ y _ ⟨a,ap,at'⟩ ⟨b,bp,bt⟩
    obtain ⟨n,m,k,nw,_,fk,dc,aq⟩ := (form a).mp at'
    obtain ⟨n',m',k',_,_,fk',dc',bq⟩ := (form b).mp bt
    obtain ⟨zn,xm⟩ := J.injective ap aq
    obtain ⟨zn',ym⟩ := J.injective bp bq
    have nn : n'=n := e.inj (zn'.symm.trans zn)
    subst n'
    obtain ⟨v,_,_,only⟩ := gh_cj_generic_one_digit W loc codes edge g nw
    exact xm.trans ((congrArg e.map ((only m k fk dc).trans (only m' k' fk' dc').symm)).trans ym.symm)

#print axioms gh_cj_decoded_real
end UltimateL.Intro.RankMarker
