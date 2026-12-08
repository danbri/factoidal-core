#import <UIKit/UIKit.h>

@interface BubblePopView : UIView
- (instancetype)initWithDocument:(NSString *)document;
/// The script session start sends dangerouslyPermitAudio: a real-time AudioContext of the page
/// starts with no user activation (Risk.audioWithoutActivation; the view prints a warning at
/// start). Default NO: the autoplay rule holds. Only an app that shows its own bundled page sets
/// it (owner, 2026-12-03; CLAUDE.md, "Our own app: audio with no tap"). Each new session reads
/// the current value at start, including a session created after the first frame.
@property(nonatomic) BOOL permitAudioWithoutActivation;
/// The document URL gives its origin and resolves relative URLs. An empty or nil value uses
/// about:blank. Set it before the view enters a window. The first frame captures the URL for
/// this document and any session that starts later.
@property(nonatomic, copy) NSString *documentURL;
/// The name of the page that the app bundles (1 to 64 characters a-z, 0-9 or -). With no
/// documentURL, the engine gives the page its address foafnaut://app/NAME (issue 1473). Set it
/// before the view enters a window.
@property(nonatomic, copy) NSString *bundledPageName;
/// The engine draws the browser chrome above the page, as on the desktop host: address bar,
/// back, forward and reload (issue 1473). The address field takes text from the software
/// keyboard. The engine decides every action; a navigation loads a built-in page or the bundled
/// document again (no network yet). Set it before the view enters a window. Default NO.
@property(nonatomic) BOOL browserChrome;
/// With the chrome, the browser starts on the new tab page (owner, 2026-12-08: "Also we need a start
/// page"). YES starts it on the bundled page: the launch option -BubblePopStartPage bundled of the
/// measured phone runs (tools/ios/phone.sh run). Set it before the first document start.
@property(nonatomic) BOOL startOnBundledPage;
@end
