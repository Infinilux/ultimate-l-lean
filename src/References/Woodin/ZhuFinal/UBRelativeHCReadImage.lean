import UBRelativeHCReconstruct
import UBRelativeSectionReaderImage
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol UltimateL.RouteOrdGame
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M N : Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (e:FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "K0" => ZF.modelsKP W
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l K0
set_option maxHeartbeats 5000000

include Z W in
theorem vp_hc_decode_image_iff {w o f g b a:N.Domain}
    (hw:N.IsOmega w) (idx:Kc_index_d I w f g)
    (bf:Fn0_d w w b) :
    HCDecoded (M:=N) w o f g b a ↔
    HCDecoded (M:=M) (e.map w) (e.map o) (e.map f) (e.map g) (e.map b) (e.map a) := by
  constructor
  · rintro ⟨D,T,F,code⟩
    exact ⟨e.map D,e.map T,e.map F,Kc_iso_d.image_l W Z e.map e.inj e.full code⟩
  · rintro ⟨D,T,F,code⟩
    obtain ⟨a',D',T',F',code',eq⟩ := hc_pull_code_cert W Z e hw idx bf code
    exact (e.inj eq) ▸ ⟨D',T',F',code'⟩

theorem vp_hc_read_image_iff {w o f g R S L H c σ d a:N.Domain}
    (real:Baire_d I w R) (ix:Kc_index_d I w f g)
    (lf:N.IsSetFunctionFromTo I L w w) (hf:N.IsSetFunctionFromTo I H w w)
    (ords:∀ a,M.IsOrdinal a→∃ i,e.map i=a) :
    VpHCReadValue W w o f g R S L H c σ d a ↔
    VpHCReadValue Z (e.map w) (e.map o) (e.map f) (e.map g) (e.map R)
      (e.map S) (e.map L) (e.map H) (e.map c) (e.map σ) (e.map d) (e.map a) := by
  constructor
  · rintro ⟨x,xR,r,rR,t,tR,b,bR,cx,xd,follow,ex,et,td,eb,hc⟩
    have rf := (real.2 r).mp rR
    have tf := (real.2 t).mp tR
    exact ⟨e.map x,e.mem.mpr xR,e.map r,e.mem.mpr rR,e.map t,e.mem.mpr tR,e.map b,e.mem.mpr bR,
      (vp_rel_image_iff Z W e ords).mp cx,(degree_reader_image Z W e ords).mp xd,
      (actual_follows_absolute Z W e false real.1 (fn0_of_function_l K0 rf)).mp follow,
      (reader_re_image Z W e lf rf).mp ex,(reader_re_image Z W e hf rf).mp et,
      (degree_reader_image Z W e ords).mp td,(reader_re_image Z W e hf tf).mp eb,
      (vp_hc_decode_image_iff Z W e real.1 ix (fn0_of_function_l K0 ((real.2 b).mp bR))).mp hc⟩
  · rintro ⟨x,xR,r,rR,t,tR,b,bR,cx,xd,follow,ex,et,td,eb,hc⟩
    obtain ⟨x',x'R,rfl⟩ := (e.full R x).mp xR
    obtain ⟨r',r'R,rfl⟩ := (e.full R r).mp rR
    obtain ⟨t',t'R,rfl⟩ := (e.full R t).mp tR
    obtain ⟨b',b'R,rfl⟩ := (e.full R b).mp bR
    have rf := (real.2 r').mp r'R
    have tf := (real.2 t').mp t'R
    exact ⟨x',x'R,r',r'R,t',t'R,b',b'R,
      (vp_rel_image_iff Z W e ords).mpr cx,(degree_reader_image Z W e ords).mpr xd,
      (actual_follows_absolute Z W e false real.1 (fn0_of_function_l K0 rf)).mpr follow,
      (reader_re_image Z W e lf rf).mpr ex,(reader_re_image Z W e hf rf).mpr et,
      (degree_reader_image Z W e ords).mpr td,(reader_re_image Z W e hf tf).mpr eb,
      (vp_hc_decode_image_iff Z W e real.1 ix (fn0_of_function_l K0 ((real.2 b').mp b'R))).mpr hc⟩

/-- Every ambient decoded value is literally old, not just equivalent
to an old HC code. This is needed to reflect uniqueness of reads. -/
theorem vp_hc_read_value_old {w o f g R S L H c σ d:N.Domain} {a:M.Domain}
    (real:Baire_d I w R) (ix:Kc_index_d I w f g)
    (read:VpHCReadValue Z (e.map w) (e.map o) (e.map f) (e.map g) (e.map R)
      (e.map S) (e.map L) (e.map H) (e.map c) (e.map σ) (e.map d) a) :
    ∃ a',e.map a'=a := by
  obtain ⟨x,xR,r,rR,t,tR,b,bR,_,_,_,_,_,_,_,D,T,F,code⟩ := read
  obtain ⟨b',b'R,rfl⟩ := (e.full R b).mp bR
  obtain ⟨a',D',T',F',code',eq⟩ := hc_pull_code_cert W Z e real.1 ix
    (fn0_of_function_l K0 ((real.2 b').mp b'R)) code
  exact ⟨a',eq⟩

#print axioms vp_hc_decode_image_iff
#print axioms vp_hc_read_image_iff
#print axioms vp_hc_read_value_old
end UltimateL.HODSeat.RelativeDegree
