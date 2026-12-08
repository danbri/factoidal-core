#import <UIKit/UIKit.h>
#import <CommonCrypto/CommonDigest.h>
#ifdef BUBBLEPOP_VIEW_PROBE
#import "BubblePopView.h"
#import "BubblePopMemory.h"
#import "BubblePopStartup.h"
#endif

@interface ProbeAppDelegate : UIResponder <UIApplicationDelegate>
@end

@implementation ProbeAppDelegate
@end

@interface ProbeSceneDelegate : UIResponder <UIWindowSceneDelegate>
@property(nonatomic, strong) UIWindow *window;
@end

@implementation ProbeSceneDelegate
- (void)scene:(UIScene *)scene
    willConnectToSession:(UISceneSession *)session
                 options:(UISceneConnectionOptions *)options {
    (void)session;
    (void)options;
    if (![scene isKindOfClass:UIWindowScene.class]) {
        return;
    }

    self.window = [[UIWindow alloc] initWithWindowScene:(UIWindowScene *)scene];
    UIViewController *controller = [UIViewController new];
    controller.view.backgroundColor = UIColor.systemBackgroundColor;
#ifdef BUBBLEPOP_VIEW_PROBE
    NSURL *page = [NSBundle.mainBundle URLForResource:@"FirstPage" withExtension:@"html"];
    NSString *document = page ? [NSString stringWithContentsOfURL:page
                                                         encoding:NSUTF8StringEncoding
                                                            error:NULL] : nil;
    if (!document) {
        NSLog(@"Missing bundled FirstPage.html");
        return;
    }
    // Which page the app shows: {"bubblepopPage":{"file":"FirstPage.html","bytes":N,"sha256":".."}}.
    // The build prints the same SHA-256 (build-device.sh inputs, build-info.json firstPage). The
    // hash names the file; it is not a security check.
    BubblePopStartupMark(kStartupPageRead);
    NSData *pageBytes = [NSData dataWithContentsOfURL:page];
    unsigned char digest[CC_SHA256_DIGEST_LENGTH];
    CC_SHA256(pageBytes.bytes, (CC_LONG)pageBytes.length, digest);
    char hex[2 * CC_SHA256_DIGEST_LENGTH + 1];
    for (int i = 0; i < CC_SHA256_DIGEST_LENGTH; i++) snprintf(hex + 2 * i, 3, "%02x", digest[i]);
    fprintf(stderr, "{\"bubblepopPage\":{\"file\":\"FirstPage.html\",\"bytes\":%lu,\"sha256\":\"%s\"}}\n",
        (unsigned long)pageBytes.length, hex);
    // The page is laid out inside the safe area: a view that fills the window draws the top of
    // the page under the status bar and the Dynamic Island, and the bottom under the home
    // indicator. The engine is given the safe-area size as its viewport.
    BubblePopView *view = [[BubblePopView alloc] initWithDocument:document];
    // The app shows only its own bundled page, so its audio may start with no tap. Owner,
    // 2026-12-03, verbatim: "we are in an app not a browser showing untrusted web content and it
    // is our browser engine, so we can suspend the rule about needing a touch or click before
    // audio engages." A host that shows other web content leaves this NO.
    view.permitAudioWithoutActivation = YES;
    // The bundled page is declared by name; the engine gives its address, foafnaut://app/first
    // (issue 1473). With the browser chrome, that address loads the bundled page again (history,
    // reload), and the address field does not take the focus at start.
    view.bundledPageName = @"first";
    // The browser starts on the new tab page (owner, 2026-12-08, verbatim: "Also we need a start
    // page - i can't watch that animation every time we browse."). -BubblePopStartPage bundled
    // starts it on the bundled ident page: tools/ios/phone.sh run passes it, so the measured
    // phone runs keep measuring that page.
    view.startOnBundledPage = [[NSUserDefaults.standardUserDefaults stringForKey:@"BubblePopStartPage"]
        isEqualToString:@"bundled"];
    // The engine-drawn browser chrome (issue 1473, step 1): on unless -BubblePopBrowser 0, which
    // keeps the plain ident page for comparison runs.
    NSNumber *browser = [NSUserDefaults.standardUserDefaults objectForKey:@"BubblePopBrowser"];
    view.browserChrome = browser == nil || [NSUserDefaults.standardUserDefaults integerForKey:@"BubblePopBrowser"] != 0;
    controller.view.backgroundColor = UIColor.blackColor;
    controller.overrideUserInterfaceStyle = UIUserInterfaceStyleDark;
    view.translatesAutoresizingMaskIntoConstraints = NO;
    [controller.view addSubview:view];
    UILayoutGuide *safe = controller.view.safeAreaLayoutGuide;
    [NSLayoutConstraint activateConstraints:@[
        [view.topAnchor constraintEqualToAnchor:safe.topAnchor],
        [view.bottomAnchor constraintEqualToAnchor:safe.bottomAnchor],
        [view.leadingAnchor constraintEqualToAnchor:safe.leadingAnchor],
        [view.trailingAnchor constraintEqualToAnchor:safe.trailingAnchor]
    ]];
#else
    UILabel *label = [UILabel new];
    label.text = @"Foafnaut iOS toolchain probe";
    label.font = [UIFont preferredFontForTextStyle:UIFontTextStyleBody];
    label.adjustsFontForContentSizeCategory = YES;
    label.translatesAutoresizingMaskIntoConstraints = NO;
    [controller.view addSubview:label];
    [NSLayoutConstraint activateConstraints:@[
        [label.centerXAnchor constraintEqualToAnchor:controller.view.centerXAnchor],
        [label.centerYAnchor constraintEqualToAnchor:controller.view.centerYAnchor]
    ]];
#endif
    self.window.rootViewController = controller;
    [self.window makeKeyAndVisible];
}
@end

int main(int argc, char *argv[]) {
#ifdef BUBBLEPOP_VIEW_PROBE
    BubblePopStartupMark(kStartupMain);
    // Before the engine allocates: mimalloc's regions get their own tag (BubblePopMemory.h).
    // Only the view probe links the engine and mimalloc (mi_option_set); the plain UIKit probe
    // of build-probe.sh has neither, so the call has the guard of its import.
    BubblePopTagMimallocMemory();
#endif
    @autoreleasepool {
        return UIApplicationMain(argc, argv, nil, NSStringFromClass(ProbeAppDelegate.class));
    }
}
